# Project tools

For the four-range selection proof, [generate or compare the mixed cells and junctions](../verification/coefficients/README.md#lean-certificate-inputs) with `lean_tube.py`. Reproduce the comparison certificates with `lean_gap.py`, `lean_low.py`, `lean_slack.py`, `lean_early.py`, `lean_rim.py` and `lean_pair.py` in the same folder. The [new checks](../verification/coefficients/README.md#unit-residual-maximum) cover the quartic envelope, both sides of the tie and the five-variable slack exclusion. See [asymmetric double slides](../verification/coefficients/README.md#asymmetric-double-slides) for the signed determinant, polynomial witness, derivative cover and direction scan. Lean checks the certificates. The numerical scan is exploratory. The [formal scope](../verification/CompactLean.md) distinguishes selection from global optimality.

Use the repository root as the working directory. Keep source files here or in [verification](../verification/README.md). Choose fresh output locations outside the checkout for temporary runs. Preserve the bytes of a published snapshot. A working run can be compared with its own inputs independently of the tagged record.

## Verification

- [check_references.py](check_references.py) compares tracked Markdown with the working source files, manuscript tables and a matching Lean compiler index. Stage newly added paths before running `python -B tools/check_references.py .lake/agentmap-lean.json`. It checks local destinations, declaration ranges, article-to-paper mappings and per-module theorem counts. It does not resolve external URLs or inspect page layout.
- [check_rejection.py](check_rejection.py) submits two temporary negative controls to Lean over standard input after the library build. Run `python -B tools/check_rejection.py`. Each probe must fail at its own gate. Missing imports and unrelated compiler errors fail the check.
- [check_snapshot.py](check_snapshot.py) checks the source manifest, paper hashes, allowed axiom lists, module count, generator independence message, inventory roots and optional Lean compiler index. Supply a directory containing `inputs.sha256`, `audit.txt` and `theorems.tsv`. For example, `python -B tools/check_snapshot.py ../run --index ../run/.lake/agentmap-lean.json` uses the index of the exact source copy. A matching log alone cannot certify that someone ran the compiler.
- [verify_linux.py](verify_linux.py) runs a clean package build inside a disposable Linux amd64 Docker container. It requires Python 3.14 with Zstandard, Docker, an existing local Debian-compatible image containing Git and the build prerequisites, and the pinned dependency store. Use `python -B tools/verify_linux.py --help` for options. Set `--image` to a local image, `--store` to the prepared archive and `--draft` for the current unrecorded working inputs. Normal runs use offline networking. `--prepare` permits online dependency preparation and requires the pinned Lean archive. Keep the store outside Git. Test with `python -B tools/test_verify_linux.py`.
- [compare_runs.py](compare_runs.py) compares a reviewed JSON profile with two local capture directories. The profile records the expected manifest, audit and two inventory SHA-256 values plus the exact lists of differing generated Mathlib helpers. See [the synthetic tests](test_compare_runs.py) for its schema and run `python -B tools/test_compare_runs.py`. [The tagged comparison](../verification/compare_runs.py) has a separate two-directory interface.
- [The coefficient and iteration tools](../verification/coefficients/README.md) include their own commands, sample domains and limits. [The elimination guide](../verification/Elimination.md) explains the distinction between the formal recursive selector and the independent calculations.
- [ignored_files.py](ignored_files.py) uses Python 3.12 or later and Git. Run `python -B tools/ignored_files.py ../ignore-review` with a new output directory. `git-entries.tsv` gives every ignored path reported by Git, its rule, origin and category. `all-files.tsv` expands directory entries, including nested dependency checkouts, excluding Git internals. It does not follow directory links. Inspect the paths, including those in recognized categories. A category is a review aid and cannot establish that the classification is correct. Keep inventories private because they contain local filenames.
- [update_review_snapshot.py](update_review_snapshot.py) stages new fingerprints for the local blank mechanics questionnaires. Use `python -B tools/update_review_snapshot.py INPUT_FOLDER NEW_FOLDER` with pypdf. It checks the form size, field values and widget layout, preserves the first nine page streams and refuses a completed form or existing output directory. Review the questions, locators and rendered changes separately. Keep the packets private.

## Manuscript production

The source of each edition is its Markdown file under [paper](../paper/README.md). The Word scripts require Windows, Word desktop with COM support, Python with python-docx, lxml, latex2mathml and pypdf, and Poppler with pdftoppm. The full article also uses the native note helpers `insert_note.py` and `footnotes_report.py` from the external document tools. Set `CONTACT_NOTE_TOOLS` to the directory containing both. Install these dependencies separately. The repository contains the project-specific code only.

Use `CONTACT_PYTHON` and `CONTACT_PDFTOPPM` for explicit executable paths, or let the builders look them up on PATH. The Python converters read `MML2OMML_PATH` when the Office MathML stylesheet is outside the default Office 16 location. Set local paths in the launching environment. Run exports in a separate PowerShell session because they change its temporary directory or working directory.

```powershell
$paper = (Resolve-Path -LiteralPath 'paper').Path
$tools = (Resolve-Path -LiteralPath 'tools/article').Path
$out = [IO.Path]::GetFullPath('../review-editions')
& "$tools/render.ps1" -SourceRoot $paper -OutputRoot "$out/article"
& "$tools/render-companions.ps1" -SourceRoot $paper -OutputRoot "$out/companions"
```

Both output directories must be new. [render.ps1](article/render.ps1) runs [manuscript.py](article/manuscript.py), updates the contents, saves Word and PDF editions and renders page images. [render-companions.ps1](article/render-companions.ps1) uses [companion.py](article/companion.py) to generate and check A, B and C. The builders encode the article layout, tables, attribution and date. Review these when revising the publication. They use a separate hidden Word instance and refuse an instance with open documents.

Verify the main edition with `python -B verification/check_article.py ../review-editions/article`. To repeat a companion check, use `python -B tools/article/companion.py check c ../review-editions/companions/paper-c` and substitute the corresponding letter twice for the other papers. Inspect each changed page and compare the other rendered pages with previously reviewed images. Copy the approved editions into `paper/` together with the corresponding Markdown.

## Release maintenance

[package_release.py](package_release.py) takes an annotated tag, the full approved commit and a fresh destination outside the repository. It verifies tag identity, metadata and source digests, then checks each ZIP entry. It also prepares the three comprehensive article assets. It does not create Git refs.

[github_release.ps1](github_release.ps1) is specific to this GitHub project. It reads an approved manifest, title and release notes from a separate directory and obtains authentication from Git Credential Manager at runtime. `Check` reads and verifies the remote target. `Draft` and `Publish` change GitHub and require separate explicit authorization. Never store credentials or personal release data in the repository. Review the deposit implications before publication.
