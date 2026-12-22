import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure SendBlockEntries (r : KernelRun) (t : Nat) : Prop where
  at1630 : ExecutesSite r t 0x1630
  at1631 : ExecutesSite r t 0x1631
  at1634 : ExecutesSite r t 0x1634
  at1636 : ExecutesSite r t 0x1636
  at1637 : ExecutesSite r t 0x1637
  at163a : ExecutesSite r t 0x163a
  at163d : ExecutesSite r t 0x163d
  at1642 : ExecutesSite r t 0x1642
  at1645 : ExecutesSite r t 0x1645
  at164a : ExecutesSite r t 0x164a
  at164d : ExecutesSite r t 0x164d
  at164f : ExecutesSite r t 0x164f
  at1656 : ExecutesSite r t 0x1656
  at1658 : ExecutesSite r t 0x1658
  at165f : ExecutesSite r t 0x165f
  at1661 : ExecutesSite r t 0x1661
  at1664 : ExecutesSite r t 0x1664
  at1667 : ExecutesSite r t 0x1667
  at166c : ExecutesSite r t 0x166c
  at166f : ExecutesSite r t 0x166f
  at1672 : ExecutesSite r t 0x1672
  at1677 : ExecutesSite r t 0x1677
  at167a : ExecutesSite r t 0x167a
  at167d : ExecutesSite r t 0x167d
  at1680 : ExecutesSite r t 0x1680
  at1681 : ExecutesSite r t 0x1681
  at1683 : ExecutesSite r t 0x1683
  at1684 : ExecutesSite r t 0x1684

theorem SendBlockEntries.range {r : KernelRun} {t : Nat} (h : SendBlockEntries r t) :
    SiteRange r t 0x1630 0x1685 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1631) (h.at1630) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1634) (h.at1631) (by decide +kernel))
    (SiteRange.one (b := 0x1636) (h.at1634) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1637) (h.at1636) (by decide +kernel))
    (SiteRange.one (b := 0x163a) (h.at1637) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x163d) (h.at163a) (by decide +kernel))
    (SiteRange.one (b := 0x1642) (h.at163d) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1645) (h.at1642) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x164a) (h.at1645) (by decide +kernel))
    (SiteRange.one (b := 0x164d) (h.at164a) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x164f) (h.at164d) (by decide +kernel))
    (SiteRange.one (b := 0x1656) (h.at164f) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1658) (h.at1656) (by decide +kernel))
    (SiteRange.one (b := 0x165f) (h.at1658) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1661) (h.at165f) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1664) (h.at1661) (by decide +kernel))
    (SiteRange.one (b := 0x1667) (h.at1664) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x166c) (h.at1667) (by decide +kernel))
    (SiteRange.one (b := 0x166f) (h.at166c) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1672) (h.at166f) (by decide +kernel))
    (SiteRange.one (b := 0x1677) (h.at1672) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x167a) (h.at1677) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x167d) (h.at167a) (by decide +kernel))
    (SiteRange.one (b := 0x1680) (h.at167d) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1681) (h.at1680) (by decide +kernel))
    (SiteRange.one (b := 0x1683) (h.at1681) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1684) (h.at1683) (by decide +kernel))
    (SiteRange.one (b := 0x1685) (h.at1684) (by decide +kernel)))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
