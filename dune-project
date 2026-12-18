(lang dune 3.21)
(using rocq 0.11)
(using directory-targets 0.1)

(name ursa-major)

(generate_opam_files true)

(source
 (github CharlesAverill/ursa-major))

(authors
 "Charles Averill")

(maintainers
 "Charles Averill")

(license "INRIA Non-Commercial License Agreement (CompCert), GPL-3.0-or-later (Koika, Ursa Major additions)")

(documentation https://github.com/CharlesAverill/ursa-major)

(package
 (name ursa-major)
 (synopsis "Heterogeneous CompCert: compile C functions to Koika hardware")
 (description "A fork of CompCert that compiles functions marked __attribute__((hardware)) to Koika rule-based hardware, with MMIO driver stubs and greedy event forwarding.")
 (depends
   (dune (>= 3.21.0))
   (rocq-core (>= 9.3.0))
   rocq-stdlib
   menhir
   zarith
   base core core_unix hashcons parsexp ppx_jane stdio))
