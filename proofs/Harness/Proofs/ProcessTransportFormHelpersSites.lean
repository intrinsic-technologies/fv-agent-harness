import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure MoveForwardSites (r : KernelRun) (t : Nat) : Prop where
  at3f : ExecutesSite r t 0x3f
  at40 : ExecutesSite r t 0x40
  at43 : ExecutesSite r t 0x43
  at46 : ExecutesSite r t 0x46
  at49 : ExecutesSite r t 0x49
  at4b : ExecutesSite r t 0x4b
  at4e : ExecutesSite r t 0x4e
  at50 : ExecutesSite r t 0x50
  at52 : ExecutesSite r t 0x52
  at56 : ExecutesSite r t 0x56
  at5a : ExecutesSite r t 0x5a
  at5d : ExecutesSite r t 0x5d
  at60 : ExecutesSite r t 0x60
  at62 : ExecutesSite r t 0x62

theorem MoveForwardSites.range {r : KernelRun} {t : Nat} (h : MoveForwardSites r t) :
    SiteRange r t 0x3f 0x64 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x40) (h.at3f) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x43) (h.at40) (by decide +kernel))
    (SiteRange.one (b := 0x46) (h.at43) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x49) (h.at46) (by decide +kernel))
    (SiteRange.one (b := 0x4b) (h.at49) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x4e) (h.at4b) (by decide +kernel))
    (SiteRange.one (b := 0x50) (h.at4e) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x52) (h.at50) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x56) (h.at52) (by decide +kernel))
    (SiteRange.one (b := 0x5a) (h.at56) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x5d) (h.at5a) (by decide +kernel))
    (SiteRange.one (b := 0x60) (h.at5d) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x62) (h.at60) (by decide +kernel))
    (SiteRange.one (b := 0x64) (h.at62) (by decide +kernel))))))

structure MoveBackSites (r : KernelRun) (t : Nat) : Prop where
  at80 : ExecutesSite r t 0x80
  at81 : ExecutesSite r t 0x81

theorem MoveBackSites.range {r : KernelRun} {t : Nat} (h : MoveBackSites r t) :
    SiteRange r t 0x80 0x82 :=
    (SiteRange.join (SiteRange.one (b := 0x81) (h.at80) (by decide +kernel))
    (SiteRange.one (b := 0x82) (h.at81) (by decide +kernel)))

structure NowNsSites (r : KernelRun) (t : Nat) : Prop where
  at164 : ExecutesSite r t 0x164
  at165 : ExecutesSite r t 0x165
  at168 : ExecutesSite r t 0x168
  at16c : ExecutesSite r t 0x16c
  at170 : ExecutesSite r t 0x170
  at175 : ExecutesSite r t 0x175
  at178 : ExecutesSite r t 0x178
  at17a : ExecutesSite r t 0x17a
  at182 : ExecutesSite r t 0x182
  at186 : ExecutesSite r t 0x186
  at188 : ExecutesSite r t 0x188
  at18a : ExecutesSite r t 0x18a
  at18e : ExecutesSite r t 0x18e
  at18f : ExecutesSite r t 0x18f

theorem NowNsSites.range {r : KernelRun} {t : Nat} (h : NowNsSites r t) :
    SiteRange r t 0x164 0x190 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x165) (h.at164) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x168) (h.at165) (by decide +kernel))
    (SiteRange.one (b := 0x16c) (h.at168) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x170) (h.at16c) (by decide +kernel))
    (SiteRange.one (b := 0x175) (h.at170) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x178) (h.at175) (by decide +kernel))
    (SiteRange.one (b := 0x17a) (h.at178) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x182) (h.at17a) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x186) (h.at182) (by decide +kernel))
    (SiteRange.one (b := 0x188) (h.at186) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x18a) (h.at188) (by decide +kernel))
    (SiteRange.one (b := 0x18e) (h.at18a) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x18f) (h.at18e) (by decide +kernel))
    (SiteRange.one (b := 0x190) (h.at18f) (by decide +kernel))))))

structure ClockSystemSites (r : KernelRun) (t : Nat) : Prop where
  at268 : ExecutesSite r t 0x268
  at269 : ExecutesSite r t 0x269
  at26c : ExecutesSite r t 0x26c
  at26f : ExecutesSite r t 0x26f
  at274 : ExecutesSite r t 0x274

theorem ClockSystemSites.range {r : KernelRun} {t : Nat} (h : ClockSystemSites r t) :
    SiteRange r t 0x268 0x279 :=
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x269) (h.at268) (by decide +kernel))
    (SiteRange.one (b := 0x26c) (h.at269) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x26f) (h.at26c) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x274) (h.at26f) (by decide +kernel))
    (SiteRange.one (b := 0x279) (h.at274) (by decide +kernel)))))

structure ClockResumeSites (r : KernelRun) (t : Nat) : Prop where
  at27b : ExecutesSite r t 0x27b
  at27c : ExecutesSite r t 0x27c

theorem ClockResumeSites.range {r : KernelRun} {t : Nat} (h : ClockResumeSites r t) :
    SiteRange r t 0x27b 0x27d :=
    (SiteRange.join (SiteRange.one (b := 0x27c) (h.at27b) (by decide +kernel))
    (SiteRange.one (b := 0x27d) (h.at27c) (by decide +kernel)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
