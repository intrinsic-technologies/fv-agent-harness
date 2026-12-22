import Kernel.Proofs.RandomRunMixSites2069b6
import Kernel.Proofs.RandomRunMixSites206a09
import Kernel.Proofs.RandomRunMixSites206a61
import Kernel.Proofs.RandomRunMixSites206abe
import Kernel.Proofs.PrepCertExtra

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip2069bd : Site 0x2069bd (PrepCert.Form.xor32X 0x45 0xd5) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069bd : Segment 0x2069bd 0x2069c0 1 :=
  Segment.reg ip2069bd 13 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069c7 : Site 0x2069c7 (PrepCert.Form.xor32X 0x44 0xc1) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069c7 : Segment 0x2069c7 0x2069ca 1 :=
  Segment.reg ip2069c7 1 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069d0 : Site 0x2069d0 (PrepCert.Form.xor32X 0x45 0xd5) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069d0 : Segment 0x2069d0 0x2069d3 1 :=
  Segment.reg ip2069d0 13 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069e1 : Site 0x2069e1 (PrepCert.Form.xor32X 0x44 0xc1) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069e1 : Segment 0x2069e1 0x2069e4 1 :=
  Segment.reg ip2069e1 1 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069ee : Site 0x2069ee (PrepCert.Form.xor32X 0x44 0xc7) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069ee : Segment 0x2069ee 0x2069f1 1 :=
  Segment.reg ip2069ee 7 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a01 : Site 0x206a01 (PrepCert.Form.xor32X 0x44 0xc7) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a01 : Segment 0x206a01 0x206a04 1 :=
  Segment.reg ip206a01 7 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a17 : Site 0x206a17 (PrepCert.Form.xor32X 0x41 0xdb) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a17 : Segment 0x206a17 0x206a1a 1 :=
  Segment.reg ip206a17 11 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a25 : Site 0x206a25 (PrepCert.Form.xor32X 0x45 0xf9) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a25 : Segment 0x206a25 0x206a28 1 :=
  Segment.reg ip206a25 9 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a2f : Site 0x206a2f (PrepCert.Form.xor32X 0x41 0xdb) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a2f : Segment 0x206a2f 0x206a32 1 :=
  Segment.reg ip206a2f 11 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a39 : Site 0x206a39 (PrepCert.Form.xor32X 0x45 0xf9) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a39 : Segment 0x206a39 0x206a3c 1 :=
  Segment.reg ip206a39 9 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a46 : Site 0x206a46 (PrepCert.Form.xor32X 0x41 0xc4) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a46 : Segment 0x206a46 0x206a49 1 :=
  Segment.reg ip206a46 12 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a50 : Site 0x206a50 (PrepCert.Form.xor32X 0x41 0xd6) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a50 : Segment 0x206a50 0x206a53 1 :=
  Segment.reg ip206a50 14 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a5a : Site 0x206a5a (PrepCert.Form.xor32X 0x41 0xc4) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a5a : Segment 0x206a5a 0x206a5d 1 :=
  Segment.reg ip206a5a 12 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a64 : Site 0x206a64 (PrepCert.Form.xor32X 0x41 0xd6) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a64 : Segment 0x206a64 0x206a67 1 :=
  Segment.reg ip206a64 14 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a6e : Site 0x206a6e (PrepCert.Form.xor32X 0x45 0xd4) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a6e : Segment 0x206a6e 0x206a71 1 :=
  Segment.reg ip206a6e 12 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a78 : Site 0x206a78 (PrepCert.Form.xor32X 0x44 0xfe) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a78 : Segment 0x206a78 0x206a7b 1 :=
  Segment.reg ip206a78 6 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a85 : Site 0x206a85 (PrepCert.Form.xor32X 0x45 0xd4) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a85 : Segment 0x206a85 0x206a88 1 :=
  Segment.reg ip206a85 12 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a93 : Site 0x206a93 (PrepCert.Form.xor32X 0x44 0xfe) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a93 : Segment 0x206a93 0x206a96 1 :=
  Segment.reg ip206a93 6 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a9c : Site 0x206a9c (PrepCert.Form.xor32X 0x45 0xc5) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a9c : Segment 0x206a9c 0x206a9f 1 :=
  Segment.reg ip206a9c 13 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206aa6 : Site 0x206aa6 (PrepCert.Form.xor32X 0x41 0xd1) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206aa6 : Segment 0x206aa6 0x206aa9 1 :=
  Segment.reg ip206aa6 9 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ab4 : Site 0x206ab4 (PrepCert.Form.xor32X 0x45 0xc5) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ab4 : Segment 0x206ab4 0x206ab7 1 :=
  Segment.reg ip206ab4 13 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ac5 : Site 0x206ac5 (PrepCert.Form.xor32X 0x41 0xd1) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ac5 : Segment 0x206ac5 0x206ac8 1 :=
  Segment.reg ip206ac5 9 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ad7 : Site 0x206ad7 (PrepCert.Form.xor32X 0x45 0xc6) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ad7 : Segment 0x206ad7 0x206ada 1 :=
  Segment.reg ip206ad7 14 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206aec : Site 0x206aec (PrepCert.Form.xor32X 0x45 0xc6) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206aec : Segment 0x206aec 0x206aef 1 :=
  Segment.reg ip206aec 14 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206af5 : Site 0x206af5 (PrepCert.Form.xor32X 0x41 0xc3) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206af5 : Segment 0x206af5 0x206af8 1 :=
  Segment.reg ip206af5 11 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b03 : Site 0x206b03 (PrepCert.Form.xor32X 0x44 0xd1) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206b03 : Segment 0x206b03 0x206b06 1 :=
  Segment.reg ip206b03 1 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b0e : Site 0x206b0e (PrepCert.Form.xor32X 0x41 0xc3) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206b0e : Segment 0x206b0e 0x206b11 1 :=
  Segment.reg ip206b0e 11 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem mixChain : Segment 0x2069b6 0x206b11 107 :=
  (Segment.thenDo (Segment.thenDo (Segment.thenDo (Segment.thenDo (Segment.thenDo (Segment.thenDo mix2069b6
    (Segment.thenDo mix2069ba
    mix2069bd))
    (Segment.thenDo mix2069c0
    (Segment.thenDo mix2069c4
    mix2069c7)))
    (Segment.thenDo (Segment.thenDo mix2069ca
    (Segment.thenDo mix2069cd
    mix2069d0))
    (Segment.thenDo (Segment.thenDo mix2069d3
    mix2069d7)
    (Segment.thenDo mix2069da
    mix2069e1))))
    (Segment.thenDo (Segment.thenDo (Segment.thenDo mix2069e4
    (Segment.thenDo mix2069e7
    mix2069eb))
    (Segment.thenDo mix2069ee
    (Segment.thenDo mix2069f1
    mix2069f4)))
    (Segment.thenDo (Segment.thenDo mix2069f7
    (Segment.thenDo mix2069f9
    mix2069fb))
    (Segment.thenDo (Segment.thenDo mix2069fe
    mix206a01)
    (Segment.thenDo mix206a04
    mix206a07)))))
    (Segment.thenDo (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206a09
    (Segment.thenDo mix206a0c
    mix206a0e))
    (Segment.thenDo mix206a11
    (Segment.thenDo mix206a14
    mix206a17)))
    (Segment.thenDo (Segment.thenDo mix206a1a
    (Segment.thenDo mix206a1e
    mix206a22))
    (Segment.thenDo (Segment.thenDo mix206a25
    mix206a28)
    (Segment.thenDo mix206a2c
    mix206a2f))))
    (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206a32
    (Segment.thenDo mix206a36
    mix206a39))
    (Segment.thenDo (Segment.thenDo mix206a3c
    mix206a40)
    (Segment.thenDo mix206a43
    mix206a46)))
    (Segment.thenDo (Segment.thenDo mix206a49
    (Segment.thenDo mix206a4d
    mix206a50))
    (Segment.thenDo (Segment.thenDo mix206a53
    mix206a57)
    (Segment.thenDo mix206a5a
    mix206a5d))))))
    (Segment.thenDo (Segment.thenDo (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206a61
    (Segment.thenDo mix206a64
    mix206a67))
    (Segment.thenDo mix206a6b
    (Segment.thenDo mix206a6e
    mix206a71)))
    (Segment.thenDo (Segment.thenDo mix206a75
    (Segment.thenDo mix206a78
    mix206a7b))
    (Segment.thenDo (Segment.thenDo mix206a7e
    mix206a81)
    (Segment.thenDo mix206a85
    mix206a88))))
    (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206a8c
    (Segment.thenDo mix206a8f
    mix206a93))
    (Segment.thenDo (Segment.thenDo mix206a96
    mix206a99)
    (Segment.thenDo mix206a9c
    mix206a9f)))
    (Segment.thenDo (Segment.thenDo mix206aa3
    (Segment.thenDo mix206aa6
    mix206aa9))
    (Segment.thenDo (Segment.thenDo mix206aad
    mix206ab0)
    (Segment.thenDo mix206ab4
    mix206ab7)))))
    (Segment.thenDo (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206abe
    (Segment.thenDo mix206ac2
    mix206ac5))
    (Segment.thenDo mix206ac8
    (Segment.thenDo mix206acc
    mix206acf)))
    (Segment.thenDo (Segment.thenDo mix206ad1
    (Segment.thenDo mix206ad4
    mix206ad7))
    (Segment.thenDo (Segment.thenDo mix206ada
    mix206ade)
    (Segment.thenDo mix206ae1
    mix206ae4))))
    (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206ae6
    (Segment.thenDo mix206ae9
    mix206aec))
    (Segment.thenDo (Segment.thenDo mix206aef
    mix206af3)
    (Segment.thenDo mix206af5
    mix206af8)))
    (Segment.thenDo (Segment.thenDo mix206afc
    (Segment.thenDo mix206b00
    mix206b03))
    (Segment.thenDo (Segment.thenDo mix206b06
    mix206b09)
    (Segment.thenDo mix206b0b
    mix206b0e)))))))

end Kernel.Proofs.Direct.RandomRun
