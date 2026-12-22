import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure XportRecvSites (r : KernelRun) (t : Nat) : Prop where
  atddc : ExecutesSite r t 0xddc
  atddd : ExecutesSite r t 0xddd
  atde0 : ExecutesSite r t 0xde0
  atde2 : ExecutesSite r t 0xde2
  atde4 : ExecutesSite r t 0xde4
  atde6 : ExecutesSite r t 0xde6
  atde7 : ExecutesSite r t 0xde7
  atdea : ExecutesSite r t 0xdea
  atded : ExecutesSite r t 0xded
  atdf0 : ExecutesSite r t 0xdf0
  atdf5 : ExecutesSite r t 0xdf5
  atdfc : ExecutesSite r t 0xdfc
  atdff : ExecutesSite r t 0xdff
  ate06 : ExecutesSite r t 0xe06
  ate0d : ExecutesSite r t 0xe0d
  ate10 : ExecutesSite r t 0xe10
  ate12 : ExecutesSite r t 0xe12
  ate18 : ExecutesSite r t 0xe18
  ate1b : ExecutesSite r t 0xe1b
  ate21 : ExecutesSite r t 0xe21
  ate26 : ExecutesSite r t 0xe26
  ate2c : ExecutesSite r t 0xe2c
  ate31 : ExecutesSite r t 0xe31
  ate33 : ExecutesSite r t 0xe33
  ate39 : ExecutesSite r t 0xe39
  ate3e : ExecutesSite r t 0xe3e
  ate41 : ExecutesSite r t 0xe41
  ate43 : ExecutesSite r t 0xe43
  ate4a : ExecutesSite r t 0xe4a
  ate51 : ExecutesSite r t 0xe51
  ate56 : ExecutesSite r t 0xe56
  ate59 : ExecutesSite r t 0xe59
  ate5c : ExecutesSite r t 0xe5c
  ate60 : ExecutesSite r t 0xe60
  ate67 : ExecutesSite r t 0xe67
  ate6a : ExecutesSite r t 0xe6a
  ate6c : ExecutesSite r t 0xe6c
  ate6e : ExecutesSite r t 0xe6e
  ate75 : ExecutesSite r t 0xe75
  ate78 : ExecutesSite r t 0xe78
  ate7b : ExecutesSite r t 0xe7b
  ate7f : ExecutesSite r t 0xe7f
  ate83 : ExecutesSite r t 0xe83
  ate86 : ExecutesSite r t 0xe86
  ate89 : ExecutesSite r t 0xe89
  ate8b : ExecutesSite r t 0xe8b
  ate8d : ExecutesSite r t 0xe8d
  ate90 : ExecutesSite r t 0xe90
  ate97 : ExecutesSite r t 0xe97
  ate9a : ExecutesSite r t 0xe9a
  ate9d : ExecutesSite r t 0xe9d
  atea4 : ExecutesSite r t 0xea4
  ateaa : ExecutesSite r t 0xeaa
  ateb0 : ExecutesSite r t 0xeb0
  ateb2 : ExecutesSite r t 0xeb2
  ateb9 : ExecutesSite r t 0xeb9
  atec0 : ExecutesSite r t 0xec0
  atec2 : ExecutesSite r t 0xec2
  atec8 : ExecutesSite r t 0xec8
  atecd : ExecutesSite r t 0xecd
  atecf : ExecutesSite r t 0xecf
  ated1 : ExecutesSite r t 0xed1
  ated6 : ExecutesSite r t 0xed6
  ated8 : ExecutesSite r t 0xed8
  ateda : ExecutesSite r t 0xeda
  atedd : ExecutesSite r t 0xedd
  atede : ExecutesSite r t 0xede
  atee0 : ExecutesSite r t 0xee0
  atee2 : ExecutesSite r t 0xee2
  atee4 : ExecutesSite r t 0xee4
  atee5 : ExecutesSite r t 0xee5

theorem XportRecvSites.range {r : KernelRun} {t : Nat} (h : XportRecvSites r t) :
    SiteRange r t 0xddc 0xee6 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xddd) (h.atddc) (by decide +kernel))
    (SiteRange.one (b := 0xde0) (h.atddd) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xde2) (h.atde0) (by decide +kernel))
    (SiteRange.one (b := 0xde4) (h.atde2) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xde6) (h.atde4) (by decide +kernel))
    (SiteRange.one (b := 0xde7) (h.atde6) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xdea) (h.atde7) (by decide +kernel))
    (SiteRange.one (b := 0xded) (h.atdea) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xdf0) (h.atded) (by decide +kernel))
    (SiteRange.one (b := 0xdf5) (h.atdf0) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xdfc) (h.atdf5) (by decide +kernel))
    (SiteRange.one (b := 0xdff) (h.atdfc) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xe06) (h.atdff) (by decide +kernel))
    (SiteRange.one (b := 0xe0d) (h.ate06) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xe10) (h.ate0d) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xe12) (h.ate10) (by decide +kernel))
    (SiteRange.one (b := 0xe18) (h.ate12) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xe1b) (h.ate18) (by decide +kernel))
    (SiteRange.one (b := 0xe21) (h.ate1b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xe26) (h.ate21) (by decide +kernel))
    (SiteRange.one (b := 0xe2c) (h.ate26) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xe31) (h.ate2c) (by decide +kernel))
    (SiteRange.one (b := 0xe33) (h.ate31) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xe39) (h.ate33) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xe3e) (h.ate39) (by decide +kernel))
    (SiteRange.one (b := 0xe41) (h.ate3e) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xe43) (h.ate41) (by decide +kernel))
    (SiteRange.one (b := 0xe4a) (h.ate43) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xe51) (h.ate4a) (by decide +kernel))
    (SiteRange.one (b := 0xe56) (h.ate51) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xe59) (h.ate56) (by decide +kernel))
    (SiteRange.one (b := 0xe5c) (h.ate59) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xe60) (h.ate5c) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xe67) (h.ate60) (by decide +kernel))
    (SiteRange.one (b := 0xe6a) (h.ate67) (by decide +kernel))))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xe6c) (h.ate6a) (by decide +kernel))
    (SiteRange.one (b := 0xe6e) (h.ate6c) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xe75) (h.ate6e) (by decide +kernel))
    (SiteRange.one (b := 0xe78) (h.ate75) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xe7b) (h.ate78) (by decide +kernel))
    (SiteRange.one (b := 0xe7f) (h.ate7b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xe83) (h.ate7f) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xe86) (h.ate83) (by decide +kernel))
    (SiteRange.one (b := 0xe89) (h.ate86) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xe8b) (h.ate89) (by decide +kernel))
    (SiteRange.one (b := 0xe8d) (h.ate8b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xe90) (h.ate8d) (by decide +kernel))
    (SiteRange.one (b := 0xe97) (h.ate90) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xe9a) (h.ate97) (by decide +kernel))
    (SiteRange.one (b := 0xe9d) (h.ate9a) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xea4) (h.ate9d) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xeaa) (h.atea4) (by decide +kernel))
    (SiteRange.one (b := 0xeb0) (h.ateaa) (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xeb2) (h.ateb0) (by decide +kernel))
    (SiteRange.one (b := 0xeb9) (h.ateb2) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xec0) (h.ateb9) (by decide +kernel))
    (SiteRange.one (b := 0xec2) (h.atec0) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xec8) (h.atec2) (by decide +kernel))
    (SiteRange.one (b := 0xecd) (h.atec8) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xecf) (h.atecd) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xed1) (h.atecf) (by decide +kernel))
    (SiteRange.one (b := 0xed6) (h.ated1) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xed8) (h.ated6) (by decide +kernel))
    (SiteRange.one (b := 0xeda) (h.ated8) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xedd) (h.ateda) (by decide +kernel))
    (SiteRange.one (b := 0xede) (h.atedd) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xee0) (h.atede) (by decide +kernel))
    (SiteRange.one (b := 0xee2) (h.atee0) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xee4) (h.atee2) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xee5) (h.atee4) (by decide +kernel))
    (SiteRange.one (b := 0xee6) (h.atee5) (by decide +kernel)))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
