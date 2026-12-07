# Reproduce the numerical checks

From this directory use Python 3.10 or later. All arithmetic needed for the certificate decisions is implemented with the standard library. The three ZIP files beside the checker contain the input tables.

```sh
python3 -m unittest discover -s checker
python3 checker/small_steps.py --through 7
python3 checker/moment_bands.py
python3 checker/check.py --all-fixed
python3 checker/check.py
python3 checker/compact_conditioning.py --jobs 4
```

The [reference outputs](checks/) let you compare the final bounds. The release tests read the corresponding published numerical table entries from [tables.json](checks/tables.json) and the bundled Lean strip data directly. The original manuscript tests also compared the typeset wording. This distribution leaves the manuscript with the authors.

The table shared between Lean and Python at indices 10–12 has 448,576 rows in 29 rectangles. At some other indices the two arguments use different partitions or analytic estimates. The Python replay checks those numerical arguments separately. The Lean build uses the Lean sources and embedded witnesses alone.

