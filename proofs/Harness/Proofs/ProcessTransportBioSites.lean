import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure XportSendSteps (r : KernelRun) (t : Nat) : Prop where
  atc22 : ExecutesSite r t 0xc22
  atc28 : ExecutesSite r t 0xc28
  atc2b : ExecutesSite r t 0xc2b
  atc32 : ExecutesSite r t 0xc32
  atc35 : ExecutesSite r t 0xc35
  atc3b : ExecutesSite r t 0xc3b
  atc3c : ExecutesSite r t 0xc3c
  atc3f : ExecutesSite r t 0xc3f
  atc41 : ExecutesSite r t 0xc41
  atc43 : ExecutesSite r t 0xc43
  atc45 : ExecutesSite r t 0xc45
  atc47 : ExecutesSite r t 0xc47
  atc48 : ExecutesSite r t 0xc48
  atc49 : ExecutesSite r t 0xc49
  atc4c : ExecutesSite r t 0xc4c
  atc4f : ExecutesSite r t 0xc4f
  atc55 : ExecutesSite r t 0xc55
  atc58 : ExecutesSite r t 0xc58
  atc5f : ExecutesSite r t 0xc5f
  atc62 : ExecutesSite r t 0xc62
  atc69 : ExecutesSite r t 0xc69
  atc6e : ExecutesSite r t 0xc6e
  atc71 : ExecutesSite r t 0xc71
  atc74 : ExecutesSite r t 0xc74
  atc77 : ExecutesSite r t 0xc77
  atc7a : ExecutesSite r t 0xc7a
  atc7e : ExecutesSite r t 0xc7e
  atc81 : ExecutesSite r t 0xc81
  atc84 : ExecutesSite r t 0xc84
  atc87 : ExecutesSite r t 0xc87
  atc8b : ExecutesSite r t 0xc8b
  atc8e : ExecutesSite r t 0xc8e
  atc93 : ExecutesSite r t 0xc93
  atc9a : ExecutesSite r t 0xc9a
  atc9f : ExecutesSite r t 0xc9f
  atca1 : ExecutesSite r t 0xca1
  atca3 : ExecutesSite r t 0xca3
  atca6 : ExecutesSite r t 0xca6
  atcad : ExecutesSite r t 0xcad
  atcb4 : ExecutesSite r t 0xcb4
  atcb6 : ExecutesSite r t 0xcb6
  atcbb : ExecutesSite r t 0xcbb
  atcbd : ExecutesSite r t 0xcbd
  atcbf : ExecutesSite r t 0xcbf
  atcc1 : ExecutesSite r t 0xcc1
  atcc4 : ExecutesSite r t 0xcc4
  atcc7 : ExecutesSite r t 0xcc7
  atcca : ExecutesSite r t 0xcca
  atccc : ExecutesSite r t 0xccc
  atccf : ExecutesSite r t 0xccf
  atcd1 : ExecutesSite r t 0xcd1
  atcd8 : ExecutesSite r t 0xcd8
  atcda : ExecutesSite r t 0xcda
  atcdc : ExecutesSite r t 0xcdc
  atce0 : ExecutesSite r t 0xce0
  atce1 : ExecutesSite r t 0xce1
  atce3 : ExecutesSite r t 0xce3
  atce5 : ExecutesSite r t 0xce5
  atce7 : ExecutesSite r t 0xce7
  atce9 : ExecutesSite r t 0xce9
  atcea : ExecutesSite r t 0xcea

theorem XportSendSteps.range {r : KernelRun} {t : Nat} (h : XportSendSteps r t) :
    SiteRange r t 0xc22 0xceb :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc28) (h.atc22) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xc2b) (h.atc28) (by decide +kernel))
    (SiteRange.one (b := 0xc32) (h.atc2b) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc35) (h.atc32) (by decide +kernel))
    (SiteRange.one (b := 0xc3b) (h.atc35) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xc3c) (h.atc3b) (by decide +kernel))
    (SiteRange.one (b := 0xc3f) (h.atc3c) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc41) (h.atc3f) (by decide +kernel))
    (SiteRange.one (b := 0xc43) (h.atc41) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xc45) (h.atc43) (by decide +kernel))
    (SiteRange.one (b := 0xc47) (h.atc45) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc48) (h.atc47) (by decide +kernel))
    (SiteRange.one (b := 0xc49) (h.atc48) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xc4c) (h.atc49) (by decide +kernel))
    (SiteRange.one (b := 0xc4f) (h.atc4c) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc55) (h.atc4f) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xc58) (h.atc55) (by decide +kernel))
    (SiteRange.one (b := 0xc5f) (h.atc58) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc62) (h.atc5f) (by decide +kernel))
    (SiteRange.one (b := 0xc69) (h.atc62) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xc6e) (h.atc69) (by decide +kernel))
    (SiteRange.one (b := 0xc71) (h.atc6e) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc74) (h.atc71) (by decide +kernel))
    (SiteRange.one (b := 0xc77) (h.atc74) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xc7a) (h.atc77) (by decide +kernel))
    (SiteRange.one (b := 0xc7e) (h.atc7a) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc81) (h.atc7e) (by decide +kernel))
    (SiteRange.one (b := 0xc84) (h.atc81) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xc87) (h.atc84) (by decide +kernel))
    (SiteRange.one (b := 0xc8b) (h.atc87) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc8e) (h.atc8b) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xc93) (h.atc8e) (by decide +kernel))
    (SiteRange.one (b := 0xc9a) (h.atc93) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xc9f) (h.atc9a) (by decide +kernel))
    (SiteRange.one (b := 0xca1) (h.atc9f) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xca3) (h.atca1) (by decide +kernel))
    (SiteRange.one (b := 0xca6) (h.atca3) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xcad) (h.atca6) (by decide +kernel))
    (SiteRange.one (b := 0xcb4) (h.atcad) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xcb6) (h.atcb4) (by decide +kernel))
    (SiteRange.one (b := 0xcbb) (h.atcb6) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xcbd) (h.atcbb) (by decide +kernel))
    (SiteRange.one (b := 0xcbf) (h.atcbd) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xcc1) (h.atcbf) (by decide +kernel))
    (SiteRange.one (b := 0xcc4) (h.atcc1) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xcc7) (h.atcc4) (by decide +kernel))
    (SiteRange.one (b := 0xcca) (h.atcc7) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xccc) (h.atcca) (by decide +kernel))
    (SiteRange.one (b := 0xccf) (h.atccc) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xcd1) (h.atccf) (by decide +kernel))
    (SiteRange.one (b := 0xcd8) (h.atcd1) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xcda) (h.atcd8) (by decide +kernel))
    (SiteRange.one (b := 0xcdc) (h.atcda) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xce0) (h.atcdc) (by decide +kernel))
    (SiteRange.one (b := 0xce1) (h.atce0) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xce3) (h.atce1) (by decide +kernel))
    (SiteRange.one (b := 0xce5) (h.atce3) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xce7) (h.atce5) (by decide +kernel))
    (SiteRange.one (b := 0xce9) (h.atce7) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xcea) (h.atce9) (by decide +kernel))
    (SiteRange.one (b := 0xceb) (h.atcea) (by decide +kernel))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
