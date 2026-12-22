import Harness.Proofs.HighPC2bcaSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2bca

structure Steps (r : KernelRun) (t : Nat) : Prop where
  at2bc7 : ExecutesSite r t 0x2bc7
  at2bc8 : ExecutesSite r t 0x2bc8
  at2bcb : ExecutesSite r t 0x2bcb
  at2bcd : ExecutesSite r t 0x2bcd
  at2bcf : ExecutesSite r t 0x2bcf
  at2bd1 : ExecutesSite r t 0x2bd1
  at2bd3 : ExecutesSite r t 0x2bd3
  at2bd4 : ExecutesSite r t 0x2bd4
  at2bd8 : ExecutesSite r t 0x2bd8
  at2bda : ExecutesSite r t 0x2bda
  at2bde : ExecutesSite r t 0x2bde
  at2be4 : ExecutesSite r t 0x2be4
  at2bee : ExecutesSite r t 0x2bee
  at2bf4 : ExecutesSite r t 0x2bf4
  at2bf6 : ExecutesSite r t 0x2bf6
  at2bfb : ExecutesSite r t 0x2bfb
  at2c01 : ExecutesSite r t 0x2c01
  at2c07 : ExecutesSite r t 0x2c07
  at2c0a : ExecutesSite r t 0x2c0a
  at2c10 : ExecutesSite r t 0x2c10
  at2c17 : ExecutesSite r t 0x2c17
  at2c1e : ExecutesSite r t 0x2c1e
  at2c22 : ExecutesSite r t 0x2c22
  at2c24 : ExecutesSite r t 0x2c24
  at2c27 : ExecutesSite r t 0x2c27
  at2c2c : ExecutesSite r t 0x2c2c
  at2c2e : ExecutesSite r t 0x2c2e
  at2c34 : ExecutesSite r t 0x2c34
  at2c36 : ExecutesSite r t 0x2c36
  at2c3c : ExecutesSite r t 0x2c3c
  at2c42 : ExecutesSite r t 0x2c42
  at2c48 : ExecutesSite r t 0x2c48
  at2c4a : ExecutesSite r t 0x2c4a
  at2c50 : ExecutesSite r t 0x2c50
  at2c53 : ExecutesSite r t 0x2c53
  at2c59 : ExecutesSite r t 0x2c59
  at2c5e : ExecutesSite r t 0x2c5e
  at2c62 : ExecutesSite r t 0x2c62
  at2c65 : ExecutesSite r t 0x2c65
  at2c6b : ExecutesSite r t 0x2c6b
  at2c6f : ExecutesSite r t 0x2c6f
  at2c75 : ExecutesSite r t 0x2c75
  at2c7c : ExecutesSite r t 0x2c7c
  at2c7e : ExecutesSite r t 0x2c7e
  at2c85 : ExecutesSite r t 0x2c85
  at2c89 : ExecutesSite r t 0x2c89
  at2c8c : ExecutesSite r t 0x2c8c
  at2c90 : ExecutesSite r t 0x2c90
  at2c93 : ExecutesSite r t 0x2c93
  at2c98 : ExecutesSite r t 0x2c98
  at2c9b : ExecutesSite r t 0x2c9b
  at2c9e : ExecutesSite r t 0x2c9e
  at2ca4 : ExecutesSite r t 0x2ca4
  at2ca8 : ExecutesSite r t 0x2ca8
  at2cac : ExecutesSite r t 0x2cac
  at2cae : ExecutesSite r t 0x2cae
  at2cb4 : ExecutesSite r t 0x2cb4
  at2cb7 : ExecutesSite r t 0x2cb7
  at2cbd : ExecutesSite r t 0x2cbd
  at2cc1 : ExecutesSite r t 0x2cc1
  at2cc3 : ExecutesSite r t 0x2cc3
  at2cc7 : ExecutesSite r t 0x2cc7
  at2cca : ExecutesSite r t 0x2cca
  at2cce : ExecutesSite r t 0x2cce
  at2cd1 : ExecutesSite r t 0x2cd1
  at2cd3 : ExecutesSite r t 0x2cd3
  at2cd9 : ExecutesSite r t 0x2cd9
  at2cdd : ExecutesSite r t 0x2cdd
  at2ce0 : ExecutesSite r t 0x2ce0
  at2ce2 : ExecutesSite r t 0x2ce2
  at2ce5 : ExecutesSite r t 0x2ce5
  at2ceb : ExecutesSite r t 0x2ceb
  at2cf1 : ExecutesSite r t 0x2cf1
  at2cf6 : ExecutesSite r t 0x2cf6
  at2cfc : ExecutesSite r t 0x2cfc
  at2d02 : ExecutesSite r t 0x2d02
  at2d05 : ExecutesSite r t 0x2d05
  at2d08 : ExecutesSite r t 0x2d08
  at2d0a : ExecutesSite r t 0x2d0a
  at2d0c : ExecutesSite r t 0x2d0c
  at2d10 : ExecutesSite r t 0x2d10
  at2d17 : ExecutesSite r t 0x2d17
  at2d19 : ExecutesSite r t 0x2d19
  at2d1e : ExecutesSite r t 0x2d1e
  at2d20 : ExecutesSite r t 0x2d20
  at2d23 : ExecutesSite r t 0x2d23
  at2d26 : ExecutesSite r t 0x2d26
  at2d29 : ExecutesSite r t 0x2d29
  at2d2d : ExecutesSite r t 0x2d2d
  at2d32 : ExecutesSite r t 0x2d32
  at2d34 : ExecutesSite r t 0x2d34
  at2d3a : ExecutesSite r t 0x2d3a
  at2d40 : ExecutesSite r t 0x2d40
  at2d43 : ExecutesSite r t 0x2d43
  at2d46 : ExecutesSite r t 0x2d46
  at2d48 : ExecutesSite r t 0x2d48
  at2d4c : ExecutesSite r t 0x2d4c
  at2d4f : ExecutesSite r t 0x2d4f
  at2d51 : ExecutesSite r t 0x2d51
  at2d54 : ExecutesSite r t 0x2d54
  at2d56 : ExecutesSite r t 0x2d56
  at2d5d : ExecutesSite r t 0x2d5d
  at2d61 : ExecutesSite r t 0x2d61
  at2d63 : ExecutesSite r t 0x2d63
  at2d65 : ExecutesSite r t 0x2d65
  at2d67 : ExecutesSite r t 0x2d67
  at2d6b : ExecutesSite r t 0x2d6b
  at2d6e : ExecutesSite r t 0x2d6e
  at2d72 : ExecutesSite r t 0x2d72
  at2d74 : ExecutesSite r t 0x2d74
  at2d76 : ExecutesSite r t 0x2d76
  at2d7a : ExecutesSite r t 0x2d7a
  at2d7e : ExecutesSite r t 0x2d7e
  at2d82 : ExecutesSite r t 0x2d82
  at2d84 : ExecutesSite r t 0x2d84
  at2d87 : ExecutesSite r t 0x2d87
  at2d89 : ExecutesSite r t 0x2d89
  at2d8c : ExecutesSite r t 0x2d8c
  at2d8f : ExecutesSite r t 0x2d8f
  at2d95 : ExecutesSite r t 0x2d95
  at2d98 : ExecutesSite r t 0x2d98
  at2d9b : ExecutesSite r t 0x2d9b
  at2d9d : ExecutesSite r t 0x2d9d
  at2da0 : ExecutesSite r t 0x2da0
  at2da2 : ExecutesSite r t 0x2da2
  at2da4 : ExecutesSite r t 0x2da4
  at2dab : ExecutesSite r t 0x2dab
  at2daf : ExecutesSite r t 0x2daf
  at2db2 : ExecutesSite r t 0x2db2
  at2db6 : ExecutesSite r t 0x2db6
  at2db9 : ExecutesSite r t 0x2db9
  at2dc0 : ExecutesSite r t 0x2dc0
  at2dc4 : ExecutesSite r t 0x2dc4
  at2dc7 : ExecutesSite r t 0x2dc7
  at2dcb : ExecutesSite r t 0x2dcb
  at2dce : ExecutesSite r t 0x2dce
  at2dd3 : ExecutesSite r t 0x2dd3
  at2dd9 : ExecutesSite r t 0x2dd9
  at2ddc : ExecutesSite r t 0x2ddc
  at2de2 : ExecutesSite r t 0x2de2
  at2de9 : ExecutesSite r t 0x2de9
  at2ded : ExecutesSite r t 0x2ded
  at2df1 : ExecutesSite r t 0x2df1
  at2df4 : ExecutesSite r t 0x2df4
  at2df7 : ExecutesSite r t 0x2df7
  at2dfa : ExecutesSite r t 0x2dfa
  at2dfe : ExecutesSite r t 0x2dfe

variable {r : KernelRun} {t : Nat}

private theorem span2bc7 (s : Steps r t) : SiteRange r t 0x2bc7 0x2c01 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2bc8) s.at2bc7 (by decide +kernel))
          (SiteRange.one (b := 0x2bcb) s.at2bc8 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2bcd) s.at2bcb (by decide +kernel))
          (SiteRange.one (b := 0x2bcf) s.at2bcd (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2bd1) s.at2bcf (by decide +kernel))
          (SiteRange.one (b := 0x2bd3) s.at2bd1 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2bd4) s.at2bd3 (by decide +kernel))
          (SiteRange.one (b := 0x2bd8) s.at2bd4 (by decide +kernel)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2bda) s.at2bd8 (by decide +kernel))
          (SiteRange.one (b := 0x2bde) s.at2bda (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2be4) s.at2bde (by decide +kernel))
          (SiteRange.one (b := 0x2bee) s.at2be4 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2bf4) s.at2bee (by decide +kernel))
          (SiteRange.one (b := 0x2bf6) s.at2bf4 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2bfb) s.at2bf6 (by decide +kernel))
          (SiteRange.one (b := 0x2c01) s.at2bfb (by decide +kernel)))))

private theorem span2c01 (s : Steps r t) : SiteRange r t 0x2c01 0x2c4a :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2c07) s.at2c01 (by decide +kernel))
          (SiteRange.one (b := 0x2c0a) s.at2c07 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2c10) s.at2c0a (by decide +kernel))
          (SiteRange.one (b := 0x2c17) s.at2c10 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2c1e) s.at2c17 (by decide +kernel))
          (SiteRange.one (b := 0x2c22) s.at2c1e (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2c24) s.at2c22 (by decide +kernel))
          (SiteRange.one (b := 0x2c27) s.at2c24 (by decide +kernel)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2c2c) s.at2c27 (by decide +kernel))
          (SiteRange.one (b := 0x2c2e) s.at2c2c (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2c34) s.at2c2e (by decide +kernel))
          (SiteRange.one (b := 0x2c36) s.at2c34 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2c3c) s.at2c36 (by decide +kernel))
          (SiteRange.one (b := 0x2c42) s.at2c3c (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2c48) s.at2c42 (by decide +kernel))
          (SiteRange.one (b := 0x2c4a) s.at2c48 (by decide +kernel)))))

private theorem span2c4a (s : Steps r t) : SiteRange r t 0x2c4a 0x2c93 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2c50) s.at2c4a (by decide +kernel))
          (SiteRange.one (b := 0x2c53) s.at2c50 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2c59) s.at2c53 (by decide +kernel))
          (SiteRange.one (b := 0x2c5e) s.at2c59 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2c62) s.at2c5e (by decide +kernel))
          (SiteRange.one (b := 0x2c65) s.at2c62 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2c6b) s.at2c65 (by decide +kernel))
          (SiteRange.one (b := 0x2c6f) s.at2c6b (by decide +kernel)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2c75) s.at2c6f (by decide +kernel))
          (SiteRange.one (b := 0x2c7c) s.at2c75 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2c7e) s.at2c7c (by decide +kernel))
          (SiteRange.one (b := 0x2c85) s.at2c7e (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2c89) s.at2c85 (by decide +kernel))
          (SiteRange.one (b := 0x2c8c) s.at2c89 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2c90) s.at2c8c (by decide +kernel))
          (SiteRange.one (b := 0x2c93) s.at2c90 (by decide +kernel)))))

private theorem span2c93 (s : Steps r t) : SiteRange r t 0x2c93 0x2cd1 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2c98) s.at2c93 (by decide +kernel))
          (SiteRange.one (b := 0x2c9b) s.at2c98 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2c9e) s.at2c9b (by decide +kernel))
          (SiteRange.one (b := 0x2ca4) s.at2c9e (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2ca8) s.at2ca4 (by decide +kernel))
          (SiteRange.one (b := 0x2cac) s.at2ca8 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2cae) s.at2cac (by decide +kernel))
          (SiteRange.one (b := 0x2cb4) s.at2cae (by decide +kernel)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2cb7) s.at2cb4 (by decide +kernel))
          (SiteRange.one (b := 0x2cbd) s.at2cb7 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2cc1) s.at2cbd (by decide +kernel))
          (SiteRange.one (b := 0x2cc3) s.at2cc1 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2cc7) s.at2cc3 (by decide +kernel))
          (SiteRange.one (b := 0x2cca) s.at2cc7 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2cce) s.at2cca (by decide +kernel))
          (SiteRange.one (b := 0x2cd1) s.at2cce (by decide +kernel)))))

private theorem span2cd1 (s : Steps r t) : SiteRange r t 0x2cd1 0x2d10 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2cd3) s.at2cd1 (by decide +kernel))
          (SiteRange.one (b := 0x2cd9) s.at2cd3 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2cdd) s.at2cd9 (by decide +kernel))
          (SiteRange.one (b := 0x2ce0) s.at2cdd (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2ce2) s.at2ce0 (by decide +kernel))
          (SiteRange.one (b := 0x2ce5) s.at2ce2 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2ceb) s.at2ce5 (by decide +kernel))
          (SiteRange.one (b := 0x2cf1) s.at2ceb (by decide +kernel)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2cf6) s.at2cf1 (by decide +kernel))
          (SiteRange.one (b := 0x2cfc) s.at2cf6 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d02) s.at2cfc (by decide +kernel))
          (SiteRange.one (b := 0x2d05) s.at2d02 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d08) s.at2d05 (by decide +kernel))
          (SiteRange.one (b := 0x2d0a) s.at2d08 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d0c) s.at2d0a (by decide +kernel))
          (SiteRange.one (b := 0x2d10) s.at2d0c (by decide +kernel)))))

private theorem span2d10 (s : Steps r t) : SiteRange r t 0x2d10 0x2d4c :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d17) s.at2d10 (by decide +kernel))
          (SiteRange.one (b := 0x2d19) s.at2d17 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d1e) s.at2d19 (by decide +kernel))
          (SiteRange.one (b := 0x2d20) s.at2d1e (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d23) s.at2d20 (by decide +kernel))
          (SiteRange.one (b := 0x2d26) s.at2d23 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d29) s.at2d26 (by decide +kernel))
          (SiteRange.one (b := 0x2d2d) s.at2d29 (by decide +kernel)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d32) s.at2d2d (by decide +kernel))
          (SiteRange.one (b := 0x2d34) s.at2d32 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d3a) s.at2d34 (by decide +kernel))
          (SiteRange.one (b := 0x2d40) s.at2d3a (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d43) s.at2d40 (by decide +kernel))
          (SiteRange.one (b := 0x2d46) s.at2d43 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d48) s.at2d46 (by decide +kernel))
          (SiteRange.one (b := 0x2d4c) s.at2d48 (by decide +kernel)))))

private theorem span2d4c (s : Steps r t) : SiteRange r t 0x2d4c 0x2d7e :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d4f) s.at2d4c (by decide +kernel))
          (SiteRange.one (b := 0x2d51) s.at2d4f (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d54) s.at2d51 (by decide +kernel))
          (SiteRange.one (b := 0x2d56) s.at2d54 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d5d) s.at2d56 (by decide +kernel))
          (SiteRange.one (b := 0x2d61) s.at2d5d (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d63) s.at2d61 (by decide +kernel))
          (SiteRange.one (b := 0x2d65) s.at2d63 (by decide +kernel)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d67) s.at2d65 (by decide +kernel))
          (SiteRange.one (b := 0x2d6b) s.at2d67 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d6e) s.at2d6b (by decide +kernel))
          (SiteRange.one (b := 0x2d72) s.at2d6e (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d74) s.at2d72 (by decide +kernel))
          (SiteRange.one (b := 0x2d76) s.at2d74 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d7a) s.at2d76 (by decide +kernel))
          (SiteRange.one (b := 0x2d7e) s.at2d7a (by decide +kernel)))))

private theorem span2d7e (s : Steps r t) : SiteRange r t 0x2d7e 0x2db2 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d82) s.at2d7e (by decide +kernel))
          (SiteRange.one (b := 0x2d84) s.at2d82 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d87) s.at2d84 (by decide +kernel))
          (SiteRange.one (b := 0x2d89) s.at2d87 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d8c) s.at2d89 (by decide +kernel))
          (SiteRange.one (b := 0x2d8f) s.at2d8c (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2d95) s.at2d8f (by decide +kernel))
          (SiteRange.one (b := 0x2d98) s.at2d95 (by decide +kernel)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2d9b) s.at2d98 (by decide +kernel))
          (SiteRange.one (b := 0x2d9d) s.at2d9b (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2da0) s.at2d9d (by decide +kernel))
          (SiteRange.one (b := 0x2da2) s.at2da0 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2da4) s.at2da2 (by decide +kernel))
          (SiteRange.one (b := 0x2dab) s.at2da4 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2daf) s.at2dab (by decide +kernel))
          (SiteRange.one (b := 0x2db2) s.at2daf (by decide +kernel)))))

private theorem span2db2 (s : Steps r t) : SiteRange r t 0x2db2 0x2df7 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2db6) s.at2db2 (by decide +kernel))
          (SiteRange.one (b := 0x2db9) s.at2db6 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2dc0) s.at2db9 (by decide +kernel))
          (SiteRange.one (b := 0x2dc4) s.at2dc0 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2dc7) s.at2dc4 (by decide +kernel))
          (SiteRange.one (b := 0x2dcb) s.at2dc7 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2dce) s.at2dcb (by decide +kernel))
          (SiteRange.one (b := 0x2dd3) s.at2dce (by decide +kernel)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2dd9) s.at2dd3 (by decide +kernel))
          (SiteRange.one (b := 0x2ddc) s.at2dd9 (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2de2) s.at2ddc (by decide +kernel))
          (SiteRange.one (b := 0x2de9) s.at2de2 (by decide +kernel))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.one (b := 0x2ded) s.at2de9 (by decide +kernel))
          (SiteRange.one (b := 0x2df1) s.at2ded (by decide +kernel)))
        (SiteRange.join
          (SiteRange.one (b := 0x2df4) s.at2df1 (by decide +kernel))
          (SiteRange.one (b := 0x2df7) s.at2df4 (by decide +kernel)))))

private theorem span2df7 (s : Steps r t) : SiteRange r t 0x2df7 0x2e00 :=
  SiteRange.join
    (SiteRange.one (b := 0x2dfa) s.at2df7 (by decide +kernel))
    (SiteRange.join
      (SiteRange.one (b := 0x2dfe) s.at2dfa (by decide +kernel))
      (SiteRange.one (b := 0x2e00) s.at2dfe (by decide +kernel)))

theorem Steps.range (s : Steps r t) : SiteRange r t 0x2bc7 0x2e00 :=
  SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (span2bc7 s)
        (span2c01 s))
      (SiteRange.join
        (span2c4a s)
        (SiteRange.join
          (span2c93 s)
          (span2cd1 s))))
    (SiteRange.join
      (SiteRange.join
        (span2d10 s)
        (span2d4c s))
      (SiteRange.join
        (span2d7e s)
        (SiteRange.join
          (span2db2 s)
          (span2df7 s))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2bca
