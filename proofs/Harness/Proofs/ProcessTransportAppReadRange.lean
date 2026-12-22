import Harness.Proofs.ProcessTransportAppReadSites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead

structure Starts (r : KernelRun) (t : Nat) : Prop where
  at178d : ExecutesSite r t 0x178d
  at178e : ExecutesSite r t 0x178e
  at1791 : ExecutesSite r t 0x1791
  at1793 : ExecutesSite r t 0x1793
  at1795 : ExecutesSite r t 0x1795
  at1796 : ExecutesSite r t 0x1796
  at1797 : ExecutesSite r t 0x1797
  at179c : ExecutesSite r t 0x179c
  at17a3 : ExecutesSite r t 0x17a3
  at17a5 : ExecutesSite r t 0x17a5
  at17a8 : ExecutesSite r t 0x17a8
  at17ab : ExecutesSite r t 0x17ab
  at17b0 : ExecutesSite r t 0x17b0
  at17b3 : ExecutesSite r t 0x17b3
  at17b5 : ExecutesSite r t 0x17b5
  at17bc : ExecutesSite r t 0x17bc
  at17be : ExecutesSite r t 0x17be
  at17c5 : ExecutesSite r t 0x17c5
  at17c7 : ExecutesSite r t 0x17c7
  at17ce : ExecutesSite r t 0x17ce
  at17d1 : ExecutesSite r t 0x17d1
  at17d4 : ExecutesSite r t 0x17d4
  at17d9 : ExecutesSite r t 0x17d9
  at17db : ExecutesSite r t 0x17db
  at17dd : ExecutesSite r t 0x17dd
  at17e0 : ExecutesSite r t 0x17e0
  at17e2 : ExecutesSite r t 0x17e2
  at17e5 : ExecutesSite r t 0x17e5
  at17e7 : ExecutesSite r t 0x17e7
  at17ec : ExecutesSite r t 0x17ec
  at17f3 : ExecutesSite r t 0x17f3
  at17f8 : ExecutesSite r t 0x17f8
  at17fc : ExecutesSite r t 0x17fc
  at1803 : ExecutesSite r t 0x1803
  at1807 : ExecutesSite r t 0x1807
  at1809 : ExecutesSite r t 0x1809
  at180d : ExecutesSite r t 0x180d
  at180f : ExecutesSite r t 0x180f
  at1812 : ExecutesSite r t 0x1812
  at1814 : ExecutesSite r t 0x1814
  at1818 : ExecutesSite r t 0x1818
  at1819 : ExecutesSite r t 0x1819
  at181b : ExecutesSite r t 0x181b
  at181d : ExecutesSite r t 0x181d
  at181e : ExecutesSite r t 0x181e

theorem Starts.range {r : KernelRun} {t : Nat} (h : Starts r t) :
    SiteRange r t 0x178d 0x181f :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x178e) (h.at178d) (by decide +kernel))
    (SiteRange.one (b := 0x1791) (h.at178e) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1793) (h.at1791) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1795) (h.at1793) (by decide +kernel))
    (SiteRange.one (b := 0x1796) (h.at1795) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1797) (h.at1796) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x179c) (h.at1797) (by decide +kernel))
    (SiteRange.one (b := 0x17a3) (h.at179c) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x17a5) (h.at17a3) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x17a8) (h.at17a5) (by decide +kernel))
    (SiteRange.one (b := 0x17ab) (h.at17a8) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x17b0) (h.at17ab) (by decide +kernel))
    (SiteRange.one (b := 0x17b3) (h.at17b0) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x17b5) (h.at17b3) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x17bc) (h.at17b5) (by decide +kernel))
    (SiteRange.one (b := 0x17be) (h.at17bc) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x17c5) (h.at17be) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x17c7) (h.at17c5) (by decide +kernel))
    (SiteRange.one (b := 0x17ce) (h.at17c7) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x17d1) (h.at17ce) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x17d4) (h.at17d1) (by decide +kernel))
    (SiteRange.one (b := 0x17d9) (h.at17d4) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x17db) (h.at17d9) (by decide +kernel))
    (SiteRange.one (b := 0x17dd) (h.at17db) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x17e0) (h.at17dd) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x17e2) (h.at17e0) (by decide +kernel))
    (SiteRange.one (b := 0x17e5) (h.at17e2) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x17e7) (h.at17e5) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x17ec) (h.at17e7) (by decide +kernel))
    (SiteRange.one (b := 0x17f3) (h.at17ec) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x17f8) (h.at17f3) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x17fc) (h.at17f8) (by decide +kernel))
    (SiteRange.one (b := 0x1803) (h.at17fc) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1807) (h.at1803) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1809) (h.at1807) (by decide +kernel))
    (SiteRange.one (b := 0x180d) (h.at1809) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x180f) (h.at180d) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1812) (h.at180f) (by decide +kernel))
    (SiteRange.one (b := 0x1814) (h.at1812) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1818) (h.at1814) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1819) (h.at1818) (by decide +kernel))
    (SiteRange.one (b := 0x181b) (h.at1819) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x181d) (h.at181b) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x181e) (h.at181d) (by decide +kernel))
    (SiteRange.one (b := 0x181f) (h.at181e) (by decide +kernel))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
