import Harness.Proofs.ProcessTransportAppHandshakeSpec

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake

structure Sites (r : KernelRun) (t : Nat) : Prop where
  at1568 : ExecutesSite r t 0x1568
  at156a : ExecutesSite r t 0x156a
  at1570 : ExecutesSite r t 0x1570
  at1577 : ExecutesSite r t 0x1577
  at157e : ExecutesSite r t 0x157e
  at1583 : ExecutesSite r t 0x1583
  at1585 : ExecutesSite r t 0x1585
  at1587 : ExecutesSite r t 0x1587
  at158c : ExecutesSite r t 0x158c
  at158f : ExecutesSite r t 0x158f
  at1591 : ExecutesSite r t 0x1591
  at1598 : ExecutesSite r t 0x1598
  at159a : ExecutesSite r t 0x159a
  at15a1 : ExecutesSite r t 0x15a1
  at15a3 : ExecutesSite r t 0x15a3
  at15ad : ExecutesSite r t 0x15ad
  at15af : ExecutesSite r t 0x15af
  at15b6 : ExecutesSite r t 0x15b6
  at15bb : ExecutesSite r t 0x15bb
  at15bd : ExecutesSite r t 0x15bd
  at15bf : ExecutesSite r t 0x15bf
  at15c6 : ExecutesSite r t 0x15c6
  at15cb : ExecutesSite r t 0x15cb
  at15ce : ExecutesSite r t 0x15ce
  at15d0 : ExecutesSite r t 0x15d0
  at15d7 : ExecutesSite r t 0x15d7
  at15dc : ExecutesSite r t 0x15dc
  at15df : ExecutesSite r t 0x15df
  at15e1 : ExecutesSite r t 0x15e1
  at15e8 : ExecutesSite r t 0x15e8
  at15eb : ExecutesSite r t 0x15eb
  at15f0 : ExecutesSite r t 0x15f0
  at15f2 : ExecutesSite r t 0x15f2
  at15f4 : ExecutesSite r t 0x15f4
  at15fb : ExecutesSite r t 0x15fb
  at1600 : ExecutesSite r t 0x1600
  at1602 : ExecutesSite r t 0x1602
  at1604 : ExecutesSite r t 0x1604
  at1606 : ExecutesSite r t 0x1606
  at160a : ExecutesSite r t 0x160a
  at160b : ExecutesSite r t 0x160b
  at160d : ExecutesSite r t 0x160d
  at160f : ExecutesSite r t 0x160f
  at1611 : ExecutesSite r t 0x1611
  at1613 : ExecutesSite r t 0x1613
  at1614 : ExecutesSite r t 0x1614

theorem Sites.range {r : KernelRun} {t : Nat} (h : Sites r t) :
    SiteRange r t 0x1568 0x1615 :=
  (SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.one (b := 0x156a) h.at1568 (by decide +kernel))
            (SiteRange.one (b := 0x1570) h.at156a (by decide +kernel)))
          (SiteRange.join
            (SiteRange.one (b := 0x1577) h.at1570 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x157e) h.at1577 (by decide +kernel))
              (SiteRange.one (b := 0x1583) h.at157e (by decide +kernel)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.one (b := 0x1585) h.at1583 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x1587) h.at1585 (by decide +kernel))
              (SiteRange.one (b := 0x158c) h.at1587 (by decide +kernel))))
          (SiteRange.join
            (SiteRange.one (b := 0x158f) h.at158c (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x1591) h.at158f (by decide +kernel))
              (SiteRange.one (b := 0x1598) h.at1591 (by decide +kernel))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.one (b := 0x159a) h.at1598 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x15a1) h.at159a (by decide +kernel))
              (SiteRange.one (b := 0x15a3) h.at15a1 (by decide +kernel))))
          (SiteRange.join
            (SiteRange.one (b := 0x15ad) h.at15a3 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x15af) h.at15ad (by decide +kernel))
              (SiteRange.one (b := 0x15b6) h.at15af (by decide +kernel)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.one (b := 0x15bb) h.at15b6 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x15bd) h.at15bb (by decide +kernel))
              (SiteRange.one (b := 0x15bf) h.at15bd (by decide +kernel))))
          (SiteRange.join
            (SiteRange.one (b := 0x15c6) h.at15bf (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x15cb) h.at15c6 (by decide +kernel))
              (SiteRange.one (b := 0x15ce) h.at15cb (by decide +kernel)))))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.one (b := 0x15d0) h.at15ce (by decide +kernel))
            (SiteRange.one (b := 0x15d7) h.at15d0 (by decide +kernel)))
          (SiteRange.join
            (SiteRange.one (b := 0x15dc) h.at15d7 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x15df) h.at15dc (by decide +kernel))
              (SiteRange.one (b := 0x15e1) h.at15df (by decide +kernel)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.one (b := 0x15e8) h.at15e1 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x15eb) h.at15e8 (by decide +kernel))
              (SiteRange.one (b := 0x15f0) h.at15eb (by decide +kernel))))
          (SiteRange.join
            (SiteRange.one (b := 0x15f2) h.at15f0 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x15f4) h.at15f2 (by decide +kernel))
              (SiteRange.one (b := 0x15fb) h.at15f4 (by decide +kernel))))))
      (SiteRange.join
        (SiteRange.join
          (SiteRange.join
            (SiteRange.one (b := 0x1600) h.at15fb (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x1602) h.at1600 (by decide +kernel))
              (SiteRange.one (b := 0x1604) h.at1602 (by decide +kernel))))
          (SiteRange.join
            (SiteRange.one (b := 0x1606) h.at1604 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x160a) h.at1606 (by decide +kernel))
              (SiteRange.one (b := 0x160b) h.at160a (by decide +kernel)))))
        (SiteRange.join
          (SiteRange.join
            (SiteRange.one (b := 0x160d) h.at160b (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x160f) h.at160d (by decide +kernel))
              (SiteRange.one (b := 0x1611) h.at160f (by decide +kernel))))
          (SiteRange.join
            (SiteRange.one (b := 0x1613) h.at1611 (by decide +kernel))
            (SiteRange.join
              (SiteRange.one (b := 0x1614) h.at1613 (by decide +kernel))
              (SiteRange.one (b := 0x1615) h.at1614 (by decide +kernel))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
