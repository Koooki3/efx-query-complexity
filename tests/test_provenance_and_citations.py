"""Self-contained manuscript, bibliography, Lean-audit, and repository hygiene checks (zero parent-repo dependency).

Parent-workspace historical R0-M2 SHA-256 verification and local arXiv TeX anchor checks
live separately in `scripts/audit_parent_provenance.py`, which explicitly fails with exit code 2
(`BLOCKED`) when parent archive files are absent in an isolated checkout.
"""

from __future__ import annotations

import importlib.util
import re
import shutil
import subprocess
from pathlib import Path

import pytest


REPO_ROOT = Path(__file__).resolve().parents[1]
MAIN_TEX = REPO_ROOT / "paper" / "main.tex"
SUMMARY_TEX = REPO_ROOT / "paper" / "summary.tex"
REFS_BIB = REPO_ROOT / "paper" / "references.bib"
NOVELTY_MD = REPO_ROOT / "docs" / "NOVELTY-AND-CITATIONS.md"
AUDIT_AXIOMS_LEAN = REPO_ROOT / "lean" / "AuditAxioms.lean"
AUDIT_AXIOMS_PY = REPO_ROOT / "scripts" / "audit_lean_axioms.py"


def _parse_bib_keys(bib_text: str) -> set[str]:
    return set(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib_text))


def _parse_tex_cites(tex_text: str) -> set[str]:
    keys: set[str] = set()
    for grp in re.findall(r"\\cite[tp]?(?:\[[^\]]*\]){0,2}\{([^}]+)\}", tex_text):
        for item in grp.split(","):
            k = item.strip()
            if k:
                keys.add(k)
    return keys


def test_bibliography_and_citation_consistency() -> None:
    """Every \\cite in paper/main.tex exists in paper/references.bib and vice versa, with verified metadata."""
    tex_text = MAIN_TEX.read_text(encoding="utf-8")
    bib_text = REFS_BIB.read_text(encoding="utf-8")

    bib_keys = _parse_bib_keys(bib_text)
    cite_keys = _parse_tex_cites(tex_text)

    assert len(bib_keys) == 25, f"Expected 25 bibliography entries, got {len(bib_keys)}"
    assert "chen2013maximizing" in cite_keys and "10.1016/j.tcs.2013.02.033" in bib_text
    assert cite_keys, "No \\cite commands found in paper/main.tex"
    assert cite_keys - bib_keys == set(), f"Undefined citation keys: {sorted(cite_keys - bib_keys)}"
    assert bib_keys - cite_keys == set(), f"Uncited bibliography entries: {sorted(bib_keys - cite_keys)}"

    # Verify Oh, Procaccia, & Suksompong (2021) SIAM J. Discrete Math. bibliographic record
    assert "10.1137/20M1313349" in bib_text
    assert "788--813" in bib_text
    assert "number  = {2}" in bib_text or "number = {2}" in bib_text
    assert "1737--1759" not in bib_text

    # Verify Bu et al. (WINE 2024) published proceedings metadata & ACM BibTeX fields
    assert "WINE 2024" in bib_text
    assert "15534" in bib_text
    assert "348--365" in bib_text
    assert "address   = {Cham}" in bib_text

    # Verify Plaut & Roughgarden (SODA 2019) ACM BibTeX publisher + address fields
    assert "publisher = {SIAM}" in bib_text
    assert "address   = {Philadelphia, PA}" in bib_text

    # Verify Blum et al. (1973), Aziz & Rey (IJCAI 2020), Chaudhury et al. (JACM 2024), Feige (EC 2025), and Qin (2026)
    assert "10.1016/S0022-0000(73)80033-9" in bib_text
    assert "448--461" in bib_text
    assert "10.24963/ijcai.2020/6" in bib_text
    assert "10.1145/3616009" in bib_text
    assert "10.1145/3736252.3742553" in bib_text
    assert "2608.30267" in bib_text

    # Verify classic EconCS foundations & TPS/MMS references (Lipton 2004, Budish 2011, Kurokawa 2018, Caragiannis 2019,
    # Amanatidis 2018 & 2023, Ghodsi 2018, Babaioff WINE 2022 TPS, Akrami & Garg SODA 2024)
    for verified_doi in (
        "10.1145/988772.988792",
        "10.1086/664613",
        "10.24963/ijcai.2018/6",
        "10.1145/3219166.3219238",
        "10.1145/3140756",
        "10.1145/3355902",
        "10.1007/978-3-031-22832-2_14",
        "10.1016/j.artint.2023.103965",
        "10.1137/1.9781611977912.4",
    ):
        assert verified_doi in bib_text, f"Missing verified DOI {verified_doi}"

    # Verify every arXiv-bearing entry preserves arXiv ID once (no duplicate eprint + note printing under ACM style)
    assert bib_text.count("arXiv:") == 15
    assert "eprint" not in bib_text

    # Ensure previously retracted wrong arXiv IDs never reappear
    for forbidden_id in ("1807.01841", "1801.05016"):
        assert forbidden_id not in tex_text
        assert forbidden_id not in bib_text


def test_tex_structure_labels_refs_and_ec_anonymization() -> None:
    """Verify paper/main.tex, paper/summary.tex, and derived conference wrapper have balanced LaTeX, resolved refs, and double-blind anonymization."""
    wrapper_script = REPO_ROOT / "scripts" / "build_ec_submission.py"
    spec = importlib.util.spec_from_file_location("build_ec_submission", wrapper_script)
    assert spec is not None and spec.loader is not None
    wmod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(wmod)

    main_text = MAIN_TEX.read_text(encoding="utf-8")
    summary_text = SUMMARY_TEX.read_text(encoding="utf-8")
    ec_text = wmod.build_ec_tex(main_text, submission_id="123")
    anon_preprint = wmod.anonymize_preprint_tex(main_text)

    tex_variants = {
        "paper/main.tex": main_text,
        "paper/summary.tex": summary_text,
        "generated ec.tex": ec_text,
        "anonymized main.tex": anon_preprint,
    }

    for name, tex_text in tex_variants.items():
        clean_lines = [re.sub(r"(?<!\\)%.*$", "", line) for line in tex_text.splitlines()]
        clean = "\n".join(clean_lines)

        # 1. Brace balance
        depth = 0
        for ch in clean:
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                assert depth >= 0, f"Negative brace depth in {name}"
        assert depth == 0, f"Unbalanced braces in {name} (final depth={depth})"

        # 2. Environment nesting balance
        stack: list[str] = []
        for kind, env in re.findall(r"\\(begin|end)\{([^}]+)\}", clean):
            if kind == "begin":
                stack.append(env)
            else:
                assert stack and stack[-1] == env, f"Mismatched \\end{{{env}}} in {name} (stack={stack})"
                stack.pop()
        assert stack == [], f"Unclosed LaTeX environments in {name}: {stack}"

        # 3. Every \ref and \eqref resolves to an existing \label
        labels = set(re.findall(r"\\label\{([^}]+)\}", clean))
        refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", clean))
        if name != "paper/summary.tex":
            assert labels, f"No \\label found in {name}"
            assert refs, f"No \\ref/\\eqref found in {name}"
        assert refs - labels == set(), f"Unresolved LaTeX references in {name}: {sorted(refs - labels)}"

        # 4. Zero placeholder question marks
        assert "??" not in clean, f"Placeholder ?? found in {name}"
        if name != "paper/summary.tex":
            assert "\\setlength{\\emergencystretch}" in clean
            assert "\\hypersetup{hidelinks}" in clean

    # Conference wrapper checks (ACM TAPS: zero inline tikz, external vector figures + tcs theme)
    assert "ACM-Reference-Format" in ec_text
    assert "\\bibliographystyle{plainnat}" not in ec_text
    assert "\\maketitle\\clearpage" in ec_text
    assert "\\author{Submission 123}" in ec_text
    assert "\\usepackage{tikz}" not in ec_text
    assert "\\usepackage{tikz}" not in main_text
    assert "\\usepackage{graphicx}" in ec_text
    assert "\\usepackage{graphicx}" in main_text
    assert "\\usepackage[theme=tcs]{ai4math_visual}" in ec_text
    assert "\\usepackage[theme=tcs]{ai4math_visual}" in main_text

    # Anonymized outputs must never leak email or personal affiliation
    email_re = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
    for anon_name, anon_src in (("ec.tex", ec_text), ("summary.tex", summary_text), ("anon_preprint", anon_preprint)):
        assert email_re.search(anon_src) is None, f"Email address leaked in {anon_name}"
        assert "10.5281/" not in anon_src
        assert "Independent Researcher" not in anon_src, f"Affiliation leaked in {anon_name}"

    # Key mathematical hygiene & review fixes locked against regression
    assert "\\usepackage[numbers,sort&compress]{natbib}" in main_text
    assert "\\bibliographystyle{plainnat}" in main_text
    assert "\\citet{yamagata2026witness}" in main_text
    assert "\\citet{qin2026tight}" in main_text
    assert "\\citet[Section~3]{qin2026tight}" in main_text
    assert "\\citet{chaudhury2024efx}" in main_text
    assert "10z(X)-17z(Y)" in main_text
    assert "10\\,v(P_r) \\le 10\\,v(P'_r) < 17c" in main_text
    assert "B_{\\mathrm{next}}" not in main_text
    assert "A_2 = [5, 2, 3, 10]" in main_text
    assert "\\label{fig:w36}" in main_text
    assert "\\label{alg:lock-and-evict}" in main_text
    assert "\\label{app:single-bundle}" in main_text
    assert "EFXQuery.SortLPT" in main_text
    for text in (main_text, summary_text):
        assert "three-piece weight" in text
        assert "three-piece concave" not in text
    assert "convex on $[1/2,2/3]$" in main_text
    assert "55/52" in main_text
    assert "non-strict partition bound" in main_text
    assert "explicit finite query upper bounds" in main_text
    assert "Chen, Epstein, Kleiman" in summary_text
    assert "non-asymptotic" in main_text
    assert "non-asymptotic" in summary_text
    assert "stateless" in main_text
    assert "stateless" in summary_text
    assert "We directed the research" in main_text
    assert "Limitations:" in summary_text
    assert "W_{36}(c, x)" in main_text
    assert "k_* := m - n + 1" in main_text
    assert "X_\\ell \\triangle Y_\\ell" in main_text
    assert "2^{9 d}" in main_text
    assert "B = (L_{\\mathrm{free}} \\mathbin{\\Vert} P) \\mathbin{\\Vert} W" in main_text
    assert "zero \\texttt{sorryAx}" in main_text
    assert "\\tilde{v}(g) \\ge 0" in main_text
    assert "\\min(k, |B|)" in summary_text
    assert "\\frac{10}{17}" in summary_text
    assert "1/9" in summary_text
    assert "nonnegative cone $G_{\\ge 0}" in main_text
    assert "m \\log_2(2n) = O_n(m)" in main_text
    assert "\\sum_{i=1}^{m-1} \\lgp(i + 1) + m \\lgp(n)" in main_text
    assert "all-ones perturbation" in summary_text
    assert "On the all-equal input" not in summary_text
    assert "Working summary" not in summary_text
    assert "Bu, Li, Liu, Song, and Tao" in summary_text
    assert "Qin," in summary_text
    assert "unpacked arXiv TeX sources" not in main_text
    assert "Meta-Theorem~E0" not in main_text
    assert "Theorems~F1--F7b" not in main_text
    assert "Theorem~C" not in main_text
    assert "Theorem~D" not in main_text


def test_lean_audit_file_and_script_symbol_parity() -> None:
    """Ensure lean/AuditAxioms.lean and scripts/audit_lean_axioms.py lock the exact same 48 Lean symbols."""
    lean_text = AUDIT_AXIOMS_LEAN.read_text(encoding="utf-8")
    lean_syms = re.findall(r"^#print axioms\s+(\S+)\s*$", lean_text, flags=re.MULTILINE)
    assert len(lean_syms) == len(set(lean_syms)), "Duplicate #print axioms entry in lean/AuditAxioms.lean"

    spec = importlib.util.spec_from_file_location("audit_lean_axioms", AUDIT_AXIOMS_PY)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    script_syms = set(mod.EXPECTED_ALLOWED_AXIOMS.keys())

    assert set(lean_syms) == script_syms, (
        f"Symbol mismatch between lean/AuditAxioms.lean and scripts/audit_lean_axioms.py: "
        f"only_lean={sorted(set(lean_syms) - script_syms)}, only_script={sorted(script_syms - set(lean_syms))}"
    )
    assert len(script_syms) == 48


def test_manuscript_and_docs_hygiene_and_retracted_claims() -> None:
    """Enforce UTF-8 no-BOM, zero private paths/TODOs, and zero retracted claims in tracked prose."""
    tracked_prose = [
        MAIN_TEX,
        SUMMARY_TEX,
        REFS_BIB,
        REPO_ROOT / "README.md",
        REPO_ROOT / "docs" / "THEOREMS-AND-EVIDENCE.md",
        NOVELTY_MD,
        AUDIT_AXIOMS_LEAN,
        AUDIT_AXIOMS_PY,
    ]
    for opt_doc in (
        REPO_ROOT / "LICENSE",
        REPO_ROOT / "CITATION.cff",
        REPO_ROOT / ".github" / "workflows" / "ci.yml",
        REPO_ROOT / "docs" / "ANONYMOUS-README.md",
        REPO_ROOT / "docs" / "SUBMISSION-AND-HANDOFF.md",
    ):
        if opt_doc.is_file():
            tracked_prose.append(opt_doc)

    forbidden_patterns = [
        ("windows_user_path", re.compile(r"[A-Za-z]:[/\\]Users[/\\]", re.IGNORECASE)),
        ("unix_home_path", re.compile(r"/home/[A-Za-z0-9._-]+/")),
        ("placeholder_marker", re.compile(r"\bT" + "ODO" + r"\b")),
    ]
    forbidden_substrings = [
        "Proof sketch",
        "Weakest Sufficient",
        "weakest sufficient",
        "protects one designated item per bundle",
        "10-line drop-in",
        "10-line instance",
        "All finite algorithmic, combinatorial, and decision-tree theorems",
        "Wait---",
    ]
    for path in tracked_prose:
        raw = path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM detected in {path}"
        text = raw.decode("utf-8")
        for label, pattern in forbidden_patterns:
            assert not pattern.search(text), f"Forbidden pattern {label!r} found in {path.relative_to(REPO_ROOT)}"
        for needle in forbidden_substrings:
            assert needle not in text, f"Forbidden phrase {needle!r} found in {path.relative_to(REPO_ROOT)}"


def test_anonymous_bundle_collect_and_anonymity_audit(tmp_path: Path) -> None:
    """Verify the double-blind anonymous bundle enforces Git-tracked membership,
    passes zero-leak anonymity auditing (including author identity), and rejects untracked stray files.
    """
    bundle_script = REPO_ROOT / "scripts" / "build_anonymous_bundle.py"
    if not bundle_script.is_file():
        pytest.skip("Maintainer-only bundle builder is intentionally omitted from the anonymous distribution.")
    spec = importlib.util.spec_from_file_location("build_anonymous_bundle", bundle_script)
    assert spec is not None and spec.loader is not None
    bmod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(bmod)

    payloads = bmod.prepare_bundle_payloads(REPO_ROOT, require_git=True)
    assert len(payloads) >= 32
    assert "lean/EFXQuery/SortLPT.lean" in payloads
    assert "paper/figures/fig1_w36_weight.pdf" in payloads
    assert "paper/figures/fig2_bracket.pdf" in payloads
    assert "README.md" in payloads
    assert "CITATION.cff" not in payloads
    assert "Witness-Certified Fair Allocation — Anonymous Reproduction Artifact" in payloads["README.md"].decode("utf-8")
    violations = bmod.audit_payloads_anonymity(payloads)
    assert violations == [], f"Anonymity leaks detected: {violations}"

    # Negative control 1: deanonymizing email / repository URL in payload must be caught
    fake_email = "author" + "@" + "example.edu"
    fake_repo = "https://github" + ".com/example/repo"
    leaky = {"paper/main.tex": f"Contact: {fake_email}\n{fake_repo}\n".encode("utf-8")}
    assert len(bmod.audit_payloads_anonymity(leaky)) >= 2, "Anonymity auditor failed to catch identity leak"

    # B-2.5 negative controls: disallowed PDF path traversal / nested dir / leading dot and leaky PDF metadata/text
    assert bmod.audit_payloads_anonymity({"paper/figures/nested/bad.pdf": b"%PDF-1.4\n"})
    assert bmod.audit_payloads_anonymity({"paper/figures/../escape.pdf": b"%PDF-1.4\n"})
    pymupdf = pytest.importorskip("pymupdf")
    with pymupdf.open() as clean_doc:
        pg_clean = clean_doc.new_page()
        pg_clean.insert_text((72, 72), "Clean body text")
        clean_pdf_bytes = clean_doc.tobytes()
    assert bmod.audit_payloads_anonymity({"paper/figures/.hidden.pdf": clean_pdf_bytes})
    with pymupdf.open() as leaky_doc:
        pg = leaky_doc.new_page()
        pg.insert_text((72, 72), "Clean body text")
        leaky_doc.set_metadata({"author": fake_email, "subject": fake_repo})
        leaky_pdf_bytes = leaky_doc.tobytes()
    assert bmod.audit_payloads_anonymity({"paper/figures/leak_meta.pdf": leaky_pdf_bytes})

    # Negative control 2: untracked stray file inside an allowlisted directory must be rejected
    checkout = tmp_path / "checkout"
    checkout.mkdir()
    for path in [*bmod.collect_bundle_files(REPO_ROOT), REPO_ROOT / bmod.ANON_README_SOURCE]:
        target = checkout / path.relative_to(REPO_ROOT)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
    inventory = checkout / "BUNDLE.sha256"
    with pytest.raises(ValueError, match="BUNDLE.sha256"):
        bmod.prepare_bundle_payloads(checkout)
    files = bmod.collect_bundle_files(REPO_ROOT)
    inventory.write_text(bmod.bundle_inventory(REPO_ROOT, files), encoding="utf-8")
    assert bmod.prepare_bundle_payloads(checkout) == payloads
    manuscript = checkout / "paper/main.tex"
    original = manuscript.read_bytes()
    manuscript.write_bytes(original + b"% changed")
    with pytest.raises(ValueError, match="inventory mismatch"):
        bmod.prepare_bundle_payloads(checkout)
    manuscript.write_bytes(original)
    extra = checkout / "tests/extra.py"
    extra.write_text("# additional input", encoding="utf-8")
    with pytest.raises(ValueError, match="inventory mismatch"):
        bmod.prepare_bundle_payloads(checkout)
    extra.unlink()
    with pytest.raises(ValueError, match="cannot be disabled"):
        bmod.prepare_bundle_payloads(checkout, require_git=False)
    assert bmod.audit_payloads_anonymity({"example": b"10.5281/" + b"zenodo.123"})
    subprocess.run(["git", "init", "-q"], cwd=checkout, check=True)
    subprocess.run(["git", "add", "-f", "."], cwd=checkout, check=True)
    assert bmod.prepare_bundle_payloads(checkout) == payloads
    (checkout / "tests" / "untracked_stray.py").write_text("# stray\n", encoding="utf-8")
    rejected = tmp_path / "rejected.zip"
    with pytest.raises(ValueError, match=r"untracked.*tests/untracked_stray\.py"):
        bmod.build_bundle(rejected, checkout)
    assert not rejected.exists()


def test_verify_submission_pdfs_negative_controls(tmp_path: Path) -> None:
    """Negative controls: verify_submission_pdfs.py must reject missing TeX build logs and leaked emails."""
    pdf_script = REPO_ROOT / "scripts" / "verify_submission_pdfs.py"
    spec = importlib.util.spec_from_file_location("verify_submission_pdfs", pdf_script)
    assert spec is not None and spec.loader is not None
    pmod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pmod)

    try:
        import pymupdf  # type: ignore[import-not-found]
    except ImportError:
        pytest.skip("PyMuPDF not installed in this Python environment.")

    # Negative control 1: 2-page PDF without any build log -> FileNotFoundError
    doc = pymupdf.open()
    p1 = doc.new_page()
    p1.insert_text((72, 72), "Summary page 1")
    p2 = doc.new_page()
    p2.insert_text((72, 72), "Summary page 2")
    doc.save(tmp_path / "summary.pdf")
    doc.close()

    with pytest.raises(FileNotFoundError, match="Missing TeX build log"):
        pmod.check_pdf_artifact(tmp_path, "summary", kind="summary", exact_total_pages=2, require_blg=False)

    # Negative control 2: deanonymizing email in anonymized summary PDF -> AssertionError
    doc2 = pymupdf.open()
    q1 = doc2.new_page()
    q1.insert_text((72, 72), "Author: test" + "@" + "example.edu")
    q2 = doc2.new_page()
    q2.insert_text((72, 72), "Summary page 2")
    doc2.save(tmp_path / "leaky.pdf")
    doc2.close()
    (tmp_path / "leaky-build.txt").write_text("clean log\n", encoding="utf-8")

    with pytest.raises(AssertionError, match="deanonymizing"):
        pmod.check_pdf_artifact(
            tmp_path,
            "leaky",
            kind="summary",
            exact_total_pages=2,
            require_blg=False,
            enforce_anonymous=True,
        )

@pytest.mark.parametrize("location", ["metadata", "link", "attachment"])
def test_anonymous_pdf_rejects_hidden_identifiers(tmp_path: Path, location: str) -> None:
    import importlib.util

    pymupdf = pytest.importorskip("pymupdf")
    spec = importlib.util.spec_from_file_location("audit_pdf", REPO_ROOT / "scripts/verify_submission_pdfs.py")
    assert spec and spec.loader
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)
    url = "https://doi.org/10.5281/" + "zenodo.123"
    with pymupdf.open() as doc:
        page = doc.new_page()
        page.insert_text((72, 72), "Review copy")
        if location == "metadata":
            doc.set_metadata({"subject": url})
        elif location == "link":
            page.insert_link({"kind": pymupdf.LINK_URI, "from": pymupdf.Rect(72, 60, 120, 78), "uri": url})
        else:
            doc.embfile_add("source.txt", url.encode())
        doc.save(tmp_path / "review.pdf")
    (tmp_path / "review.log").write_text("clean", encoding="utf-8")
    with pytest.raises(AssertionError, match="deanonymizing"):
        audit.check_pdf_artifact(tmp_path, "review", kind="summary", enforce_anonymous=True, require_blg=False)
