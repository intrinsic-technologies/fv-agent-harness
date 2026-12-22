import Harness.Proofs.Transport.ReceiveRoutine
import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure ReceiveRoutineSites (r : KernelRun) (t : Nat) : Prop where
  at1685 : ExecutesSite r t 0x1685
  at1686 : ExecutesSite r t 0x1686
  at1689 : ExecutesSite r t 0x1689
  at168b : ExecutesSite r t 0x168b
  at168c : ExecutesSite r t 0x168c
  at168f : ExecutesSite r t 0x168f
  at1692 : ExecutesSite r t 0x1692
  at1697 : ExecutesSite r t 0x1697
  at169a : ExecutesSite r t 0x169a
  at16a1 : ExecutesSite r t 0x16a1
  at16a8 : ExecutesSite r t 0x16a8
  at16ab : ExecutesSite r t 0x16ab
  at16af : ExecutesSite r t 0x16af
  at16b4 : ExecutesSite r t 0x16b4
  at16b7 : ExecutesSite r t 0x16b7
  at16b9 : ExecutesSite r t 0x16b9
  at16bc : ExecutesSite r t 0x16bc
  at16be : ExecutesSite r t 0x16be
  at16c5 : ExecutesSite r t 0x16c5
  at16cf : ExecutesSite r t 0x16cf
  at16d2 : ExecutesSite r t 0x16d2
  at16d5 : ExecutesSite r t 0x16d5
  at16d9 : ExecutesSite r t 0x16d9
  at16dc : ExecutesSite r t 0x16dc
  at16df : ExecutesSite r t 0x16df
  at16e4 : ExecutesSite r t 0x16e4
  at16e7 : ExecutesSite r t 0x16e7
  at16ea : ExecutesSite r t 0x16ea
  at16ef : ExecutesSite r t 0x16ef
  at16f2 : ExecutesSite r t 0x16f2
  at16f5 : ExecutesSite r t 0x16f5
  at16f8 : ExecutesSite r t 0x16f8
  at16f9 : ExecutesSite r t 0x16f9
  at16fb : ExecutesSite r t 0x16fb
  at16fc : ExecutesSite r t 0x16fc

theorem ReceiveRoutineSites.range {r : KernelRun} {t : Nat} (h : ReceiveRoutineSites r t) :
    SiteRange r t 0x1685 0x16fd :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1686) (h.at1685) (by decide +kernel))
    (SiteRange.one (b := 0x1689) (h.at1686) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x168b) (h.at1689) (by decide +kernel))
    (SiteRange.one (b := 0x168c) (h.at168b) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x168f) (h.at168c) (by decide +kernel))
    (SiteRange.one (b := 0x1692) (h.at168f) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1697) (h.at1692) (by decide +kernel))
    (SiteRange.one (b := 0x169a) (h.at1697) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x16a1) (h.at169a) (by decide +kernel))
    (SiteRange.one (b := 0x16a8) (h.at16a1) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x16ab) (h.at16a8) (by decide +kernel))
    (SiteRange.one (b := 0x16af) (h.at16ab) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x16b4) (h.at16af) (by decide +kernel))
    (SiteRange.one (b := 0x16b7) (h.at16b4) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x16b9) (h.at16b7) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x16bc) (h.at16b9) (by decide +kernel))
    (SiteRange.one (b := 0x16be) (h.at16bc) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x16c5) (h.at16be) (by decide +kernel))
    (SiteRange.one (b := 0x16cf) (h.at16c5) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x16d2) (h.at16cf) (by decide +kernel))
    (SiteRange.one (b := 0x16d5) (h.at16d2) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x16d9) (h.at16d5) (by decide +kernel))
    (SiteRange.one (b := 0x16dc) (h.at16d9) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x16df) (h.at16dc) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x16e4) (h.at16df) (by decide +kernel))
    (SiteRange.one (b := 0x16e7) (h.at16e4) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x16ea) (h.at16e7) (by decide +kernel))
    (SiteRange.one (b := 0x16ef) (h.at16ea) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x16f2) (h.at16ef) (by decide +kernel))
    (SiteRange.one (b := 0x16f5) (h.at16f2) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x16f8) (h.at16f5) (by decide +kernel))
    (SiteRange.one (b := 0x16f9) (h.at16f8) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x16fb) (h.at16f9) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x16fc) (h.at16fb) (by decide +kernel))
    (SiteRange.one (b := 0x16fd) (h.at16fc) (by decide +kernel))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
