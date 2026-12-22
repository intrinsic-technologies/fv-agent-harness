import Harness.Proofs.ProcessTransportPollSites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

structure Poll75DSites (r : KernelRun) (t : Nat) : Prop where
  at75d : ExecutesSite r t 0x75d
  at75e : ExecutesSite r t 0x75e
  at761 : ExecutesSite r t 0x761
  at763 : ExecutesSite r t 0x763
  at765 : ExecutesSite r t 0x765
  at767 : ExecutesSite r t 0x767
  at769 : ExecutesSite r t 0x769
  at76a : ExecutesSite r t 0x76a
  at76e : ExecutesSite r t 0x76e
  at773 : ExecutesSite r t 0x773
  at775 : ExecutesSite r t 0x775
  at77b : ExecutesSite r t 0x77b
  at77e : ExecutesSite r t 0x77e
  at785 : ExecutesSite r t 0x785
  at78a : ExecutesSite r t 0x78a
  at78f : ExecutesSite r t 0x78f
  at792 : ExecutesSite r t 0x792
  at797 : ExecutesSite r t 0x797
  at79b : ExecutesSite r t 0x79b
  at7a1 : ExecutesSite r t 0x7a1
  at7a4 : ExecutesSite r t 0x7a4
  at7aa : ExecutesSite r t 0x7aa
  at7b0 : ExecutesSite r t 0x7b0
  at7b7 : ExecutesSite r t 0x7b7
  at7bb : ExecutesSite r t 0x7bb
  at7c1 : ExecutesSite r t 0x7c1
  at7c8 : ExecutesSite r t 0x7c8
  at7cc : ExecutesSite r t 0x7cc
  at7cf : ExecutesSite r t 0x7cf
  at7d5 : ExecutesSite r t 0x7d5
  at7db : ExecutesSite r t 0x7db
  at7e2 : ExecutesSite r t 0x7e2

theorem Poll75DSites.range {r : KernelRun} {t : Nat} (h : Poll75DSites r t) :
    SiteRange r t 0x75d 0x7e4 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x75e) (h.at75d) (by decide +kernel))
    (SiteRange.one (b := 0x761) (h.at75e) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x763) (h.at761) (by decide +kernel))
    (SiteRange.one (b := 0x765) (h.at763) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x767) (h.at765) (by decide +kernel))
    (SiteRange.one (b := 0x769) (h.at767) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x76a) (h.at769) (by decide +kernel))
    (SiteRange.one (b := 0x76e) (h.at76a) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x773) (h.at76e) (by decide +kernel))
    (SiteRange.one (b := 0x775) (h.at773) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x77b) (h.at775) (by decide +kernel))
    (SiteRange.one (b := 0x77e) (h.at77b) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x785) (h.at77e) (by decide +kernel))
    (SiteRange.one (b := 0x78a) (h.at785) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x78f) (h.at78a) (by decide +kernel))
    (SiteRange.one (b := 0x792) (h.at78f) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x797) (h.at792) (by decide +kernel))
    (SiteRange.one (b := 0x79b) (h.at797) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x7a1) (h.at79b) (by decide +kernel))
    (SiteRange.one (b := 0x7a4) (h.at7a1) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x7aa) (h.at7a4) (by decide +kernel))
    (SiteRange.one (b := 0x7b0) (h.at7aa) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x7b7) (h.at7b0) (by decide +kernel))
    (SiteRange.one (b := 0x7bb) (h.at7b7) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x7c1) (h.at7bb) (by decide +kernel))
    (SiteRange.one (b := 0x7c8) (h.at7c1) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x7cc) (h.at7c8) (by decide +kernel))
    (SiteRange.one (b := 0x7cf) (h.at7cc) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x7d5) (h.at7cf) (by decide +kernel))
    (SiteRange.one (b := 0x7db) (h.at7d5) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x7e2) (h.at7db) (by decide +kernel))
    (SiteRange.one (b := 0x7e4) (h.at7e2) (by decide +kernel)))))))

structure Poll7E4Sites (r : KernelRun) (t : Nat) : Prop where
  at7e4 : ExecutesSite r t 0x7e4
  at7e7 : ExecutesSite r t 0x7e7
  at7ea : ExecutesSite r t 0x7ea
  at7f0 : ExecutesSite r t 0x7f0
  at7f7 : ExecutesSite r t 0x7f7
  at7fd : ExecutesSite r t 0x7fd
  at803 : ExecutesSite r t 0x803
  at805 : ExecutesSite r t 0x805
  at80b : ExecutesSite r t 0x80b
  at811 : ExecutesSite r t 0x811
  at817 : ExecutesSite r t 0x817
  at819 : ExecutesSite r t 0x819
  at81f : ExecutesSite r t 0x81f
  at825 : ExecutesSite r t 0x825
  at828 : ExecutesSite r t 0x828
  at82b : ExecutesSite r t 0x82b
  at82e : ExecutesSite r t 0x82e
  at834 : ExecutesSite r t 0x834
  at83b : ExecutesSite r t 0x83b
  at83f : ExecutesSite r t 0x83f
  at843 : ExecutesSite r t 0x843
  at848 : ExecutesSite r t 0x848
  at84b : ExecutesSite r t 0x84b
  at851 : ExecutesSite r t 0x851
  at855 : ExecutesSite r t 0x855
  at858 : ExecutesSite r t 0x858
  at85e : ExecutesSite r t 0x85e
  at863 : ExecutesSite r t 0x863
  at867 : ExecutesSite r t 0x867
  at86e : ExecutesSite r t 0x86e
  at874 : ExecutesSite r t 0x874
  at878 : ExecutesSite r t 0x878

theorem Poll7E4Sites.range {r : KernelRun} {t : Nat} (h : Poll7E4Sites r t) :
    SiteRange r t 0x7e4 0x87c :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x7e7) (h.at7e4) (by decide +kernel))
    (SiteRange.one (b := 0x7ea) (h.at7e7) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x7f0) (h.at7ea) (by decide +kernel))
    (SiteRange.one (b := 0x7f7) (h.at7f0) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x7fd) (h.at7f7) (by decide +kernel))
    (SiteRange.one (b := 0x803) (h.at7fd) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x805) (h.at803) (by decide +kernel))
    (SiteRange.one (b := 0x80b) (h.at805) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x811) (h.at80b) (by decide +kernel))
    (SiteRange.one (b := 0x817) (h.at811) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x819) (h.at817) (by decide +kernel))
    (SiteRange.one (b := 0x81f) (h.at819) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x825) (h.at81f) (by decide +kernel))
    (SiteRange.one (b := 0x828) (h.at825) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x82b) (h.at828) (by decide +kernel))
    (SiteRange.one (b := 0x82e) (h.at82b) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x834) (h.at82e) (by decide +kernel))
    (SiteRange.one (b := 0x83b) (h.at834) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x83f) (h.at83b) (by decide +kernel))
    (SiteRange.one (b := 0x843) (h.at83f) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x848) (h.at843) (by decide +kernel))
    (SiteRange.one (b := 0x84b) (h.at848) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x851) (h.at84b) (by decide +kernel))
    (SiteRange.one (b := 0x855) (h.at851) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x858) (h.at855) (by decide +kernel))
    (SiteRange.one (b := 0x85e) (h.at858) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x863) (h.at85e) (by decide +kernel))
    (SiteRange.one (b := 0x867) (h.at863) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x86e) (h.at867) (by decide +kernel))
    (SiteRange.one (b := 0x874) (h.at86e) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x878) (h.at874) (by decide +kernel))
    (SiteRange.one (b := 0x87c) (h.at878) (by decide +kernel)))))))

structure Poll87CSites (r : KernelRun) (t : Nat) : Prop where
  at87c : ExecutesSite r t 0x87c
  at880 : ExecutesSite r t 0x880
  at884 : ExecutesSite r t 0x884
  at88b : ExecutesSite r t 0x88b
  at891 : ExecutesSite r t 0x891
  at897 : ExecutesSite r t 0x897
  at89b : ExecutesSite r t 0x89b
  at89f : ExecutesSite r t 0x89f
  at8a3 : ExecutesSite r t 0x8a3
  at8a9 : ExecutesSite r t 0x8a9
  at8ac : ExecutesSite r t 0x8ac
  at8af : ExecutesSite r t 0x8af
  at8b2 : ExecutesSite r t 0x8b2
  at8b8 : ExecutesSite r t 0x8b8
  at8bc : ExecutesSite r t 0x8bc
  at8bf : ExecutesSite r t 0x8bf
  at8c5 : ExecutesSite r t 0x8c5
  at8c9 : ExecutesSite r t 0x8c9
  at8cc : ExecutesSite r t 0x8cc
  at8cf : ExecutesSite r t 0x8cf
  at8d1 : ExecutesSite r t 0x8d1
  at8d8 : ExecutesSite r t 0x8d8
  at8de : ExecutesSite r t 0x8de
  at8e0 : ExecutesSite r t 0x8e0
  at8e3 : ExecutesSite r t 0x8e3
  at8e9 : ExecutesSite r t 0x8e9
  at8ef : ExecutesSite r t 0x8ef
  at8f1 : ExecutesSite r t 0x8f1
  at8f3 : ExecutesSite r t 0x8f3
  at8f9 : ExecutesSite r t 0x8f9
  at8fd : ExecutesSite r t 0x8fd
  at8ff : ExecutesSite r t 0x8ff

theorem Poll87CSites.range {r : KernelRun} {t : Nat} (h : Poll87CSites r t) :
    SiteRange r t 0x87c 0x904 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x880) (h.at87c) (by decide +kernel))
    (SiteRange.one (b := 0x884) (h.at880) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x88b) (h.at884) (by decide +kernel))
    (SiteRange.one (b := 0x891) (h.at88b) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x897) (h.at891) (by decide +kernel))
    (SiteRange.one (b := 0x89b) (h.at897) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x89f) (h.at89b) (by decide +kernel))
    (SiteRange.one (b := 0x8a3) (h.at89f) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x8a9) (h.at8a3) (by decide +kernel))
    (SiteRange.one (b := 0x8ac) (h.at8a9) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x8af) (h.at8ac) (by decide +kernel))
    (SiteRange.one (b := 0x8b2) (h.at8af) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x8b8) (h.at8b2) (by decide +kernel))
    (SiteRange.one (b := 0x8bc) (h.at8b8) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x8bf) (h.at8bc) (by decide +kernel))
    (SiteRange.one (b := 0x8c5) (h.at8bf) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x8c9) (h.at8c5) (by decide +kernel))
    (SiteRange.one (b := 0x8cc) (h.at8c9) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x8cf) (h.at8cc) (by decide +kernel))
    (SiteRange.one (b := 0x8d1) (h.at8cf) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x8d8) (h.at8d1) (by decide +kernel))
    (SiteRange.one (b := 0x8de) (h.at8d8) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x8e0) (h.at8de) (by decide +kernel))
    (SiteRange.one (b := 0x8e3) (h.at8e0) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x8e9) (h.at8e3) (by decide +kernel))
    (SiteRange.one (b := 0x8ef) (h.at8e9) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x8f1) (h.at8ef) (by decide +kernel))
    (SiteRange.one (b := 0x8f3) (h.at8f1) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x8f9) (h.at8f3) (by decide +kernel))
    (SiteRange.one (b := 0x8fd) (h.at8f9) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x8ff) (h.at8fd) (by decide +kernel))
    (SiteRange.one (b := 0x904) (h.at8ff) (by decide +kernel)))))))

structure Poll904Sites (r : KernelRun) (t : Nat) : Prop where
  at904 : ExecutesSite r t 0x904
  at908 : ExecutesSite r t 0x908
  at90b : ExecutesSite r t 0x90b
  at90d : ExecutesSite r t 0x90d
  at910 : ExecutesSite r t 0x910
  at912 : ExecutesSite r t 0x912
  at914 : ExecutesSite r t 0x914
  at916 : ExecutesSite r t 0x916
  at91a : ExecutesSite r t 0x91a
  at91c : ExecutesSite r t 0x91c
  at920 : ExecutesSite r t 0x920
  at923 : ExecutesSite r t 0x923
  at925 : ExecutesSite r t 0x925
  at92a : ExecutesSite r t 0x92a
  at92e : ExecutesSite r t 0x92e
  at935 : ExecutesSite r t 0x935
  at937 : ExecutesSite r t 0x937
  at939 : ExecutesSite r t 0x939
  at93c : ExecutesSite r t 0x93c
  at93e : ExecutesSite r t 0x93e
  at941 : ExecutesSite r t 0x941
  at945 : ExecutesSite r t 0x945
  at949 : ExecutesSite r t 0x949
  at94c : ExecutesSite r t 0x94c
  at94f : ExecutesSite r t 0x94f
  at951 : ExecutesSite r t 0x951
  at958 : ExecutesSite r t 0x958
  at95b : ExecutesSite r t 0x95b
  at961 : ExecutesSite r t 0x961
  at964 : ExecutesSite r t 0x964
  at969 : ExecutesSite r t 0x969
  at96b : ExecutesSite r t 0x96b

theorem Poll904Sites.range {r : KernelRun} {t : Nat} (h : Poll904Sites r t) :
    SiteRange r t 0x904 0x974 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x908) (h.at904) (by decide +kernel))
    (SiteRange.one (b := 0x90b) (h.at908) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x90d) (h.at90b) (by decide +kernel))
    (SiteRange.one (b := 0x910) (h.at90d) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x912) (h.at910) (by decide +kernel))
    (SiteRange.one (b := 0x914) (h.at912) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x916) (h.at914) (by decide +kernel))
    (SiteRange.one (b := 0x91a) (h.at916) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x91c) (h.at91a) (by decide +kernel))
    (SiteRange.one (b := 0x920) (h.at91c) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x923) (h.at920) (by decide +kernel))
    (SiteRange.one (b := 0x925) (h.at923) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x92a) (h.at925) (by decide +kernel))
    (SiteRange.one (b := 0x92e) (h.at92a) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x935) (h.at92e) (by decide +kernel))
    (SiteRange.one (b := 0x937) (h.at935) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x939) (h.at937) (by decide +kernel))
    (SiteRange.one (b := 0x93c) (h.at939) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x93e) (h.at93c) (by decide +kernel))
    (SiteRange.one (b := 0x941) (h.at93e) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x945) (h.at941) (by decide +kernel))
    (SiteRange.one (b := 0x949) (h.at945) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x94c) (h.at949) (by decide +kernel))
    (SiteRange.one (b := 0x94f) (h.at94c) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x951) (h.at94f) (by decide +kernel))
    (SiteRange.one (b := 0x958) (h.at951) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x95b) (h.at958) (by decide +kernel))
    (SiteRange.one (b := 0x961) (h.at95b) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x964) (h.at961) (by decide +kernel))
    (SiteRange.one (b := 0x969) (h.at964) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x96b) (h.at969) (by decide +kernel))
    (SiteRange.one (b := 0x974) (h.at96b) (by decide +kernel)))))))

structure Poll974Sites (r : KernelRun) (t : Nat) : Prop where
  at974 : ExecutesSite r t 0x974
  at977 : ExecutesSite r t 0x977
  at97e : ExecutesSite r t 0x97e
  at984 : ExecutesSite r t 0x984
  at988 : ExecutesSite r t 0x988
  at98c : ExecutesSite r t 0x98c
  at992 : ExecutesSite r t 0x992
  at995 : ExecutesSite r t 0x995
  at99b : ExecutesSite r t 0x99b
  at9a5 : ExecutesSite r t 0x9a5
  at9aa : ExecutesSite r t 0x9aa
  at9b1 : ExecutesSite r t 0x9b1
  at9b4 : ExecutesSite r t 0x9b4
  at9b8 : ExecutesSite r t 0x9b8
  at9be : ExecutesSite r t 0x9be
  at9c3 : ExecutesSite r t 0x9c3
  at9c6 : ExecutesSite r t 0x9c6
  at9c8 : ExecutesSite r t 0x9c8
  at9cc : ExecutesSite r t 0x9cc
  at9d0 : ExecutesSite r t 0x9d0
  at9d3 : ExecutesSite r t 0x9d3
  at9d9 : ExecutesSite r t 0x9d9
  at9dd : ExecutesSite r t 0x9dd
  at9e1 : ExecutesSite r t 0x9e1

theorem Poll974Sites.range {r : KernelRun} {t : Nat} (h : Poll974Sites r t) :
    SiteRange r t 0x974 0x9e4 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x977) (h.at974) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x97e) (h.at977) (by decide +kernel))
    (SiteRange.one (b := 0x984) (h.at97e) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x988) (h.at984) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x98c) (h.at988) (by decide +kernel))
    (SiteRange.one (b := 0x992) (h.at98c) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x995) (h.at992) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x99b) (h.at995) (by decide +kernel))
    (SiteRange.one (b := 0x9a5) (h.at99b) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x9aa) (h.at9a5) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x9b1) (h.at9aa) (by decide +kernel))
    (SiteRange.one (b := 0x9b4) (h.at9b1) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x9b8) (h.at9b4) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x9be) (h.at9b8) (by decide +kernel))
    (SiteRange.one (b := 0x9c3) (h.at9be) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x9c6) (h.at9c3) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x9c8) (h.at9c6) (by decide +kernel))
    (SiteRange.one (b := 0x9cc) (h.at9c8) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x9d0) (h.at9cc) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x9d3) (h.at9d0) (by decide +kernel))
    (SiteRange.one (b := 0x9d9) (h.at9d3) (by decide +kernel))))
    (SiteRange.join (SiteRange.one (b := 0x9dd) (h.at9d9) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x9e1) (h.at9dd) (by decide +kernel))
    (SiteRange.one (b := 0x9e4) (h.at9e1) (by decide +kernel)))))))

structure Poll9E9Sites (r : KernelRun) (t : Nat) : Prop where
  at9e9 : ExecutesSite r t 0x9e9
  at9ec : ExecutesSite r t 0x9ec
  at9f0 : ExecutesSite r t 0x9f0
  at9f4 : ExecutesSite r t 0x9f4
  at9f7 : ExecutesSite r t 0x9f7
  at9f9 : ExecutesSite r t 0x9f9
  at9fc : ExecutesSite r t 0x9fc

theorem Poll9E9Sites.range {r : KernelRun} {t : Nat} (h : Poll9E9Sites r t) :
    SiteRange r t 0x9e9 0x9fe :=
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x9ec) (h.at9e9) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x9f0) (h.at9ec) (by decide +kernel))
    (SiteRange.one (b := 0x9f4) (h.at9f0) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x9f7) (h.at9f4) (by decide +kernel))
    (SiteRange.one (b := 0x9f9) (h.at9f7) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x9fc) (h.at9f9) (by decide +kernel))
    (SiteRange.one (b := 0x9fe) (h.at9fc) (by decide +kernel)))))

structure Poll9FESites (r : KernelRun) (t : Nat) : Prop where
  at9fe : ExecutesSite r t 0x9fe
  ata05 : ExecutesSite r t 0xa05
  ata0b : ExecutesSite r t 0xa0b
  ata12 : ExecutesSite r t 0xa12
  ata17 : ExecutesSite r t 0xa17
  ata1a : ExecutesSite r t 0xa1a
  ata1d : ExecutesSite r t 0xa1d
  ata21 : ExecutesSite r t 0xa21
  ata24 : ExecutesSite r t 0xa24
  ata2b : ExecutesSite r t 0xa2b
  ata2d : ExecutesSite r t 0xa2d
  ata30 : ExecutesSite r t 0xa30
  ata37 : ExecutesSite r t 0xa37
  ata3a : ExecutesSite r t 0xa3a
  ata3c : ExecutesSite r t 0xa3c
  ata40 : ExecutesSite r t 0xa40
  ata44 : ExecutesSite r t 0xa44
  ata48 : ExecutesSite r t 0xa48
  ata4c : ExecutesSite r t 0xa4c
  ata4f : ExecutesSite r t 0xa4f
  ata52 : ExecutesSite r t 0xa52
  ata54 : ExecutesSite r t 0xa54
  ata57 : ExecutesSite r t 0xa57
  ata5e : ExecutesSite r t 0xa5e
  ata61 : ExecutesSite r t 0xa61
  ata68 : ExecutesSite r t 0xa68
  ata6f : ExecutesSite r t 0xa6f
  ata73 : ExecutesSite r t 0xa73
  ata75 : ExecutesSite r t 0xa75
  ata7c : ExecutesSite r t 0xa7c
  ata7e : ExecutesSite r t 0xa7e
  ata81 : ExecutesSite r t 0xa81

theorem Poll9FESites.range {r : KernelRun} {t : Nat} (h : Poll9FESites r t) :
    SiteRange r t 0x9fe 0xa88 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xa05) (h.at9fe) (by decide +kernel))
    (SiteRange.one (b := 0xa0b) (h.ata05) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xa12) (h.ata0b) (by decide +kernel))
    (SiteRange.one (b := 0xa17) (h.ata12) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xa1a) (h.ata17) (by decide +kernel))
    (SiteRange.one (b := 0xa1d) (h.ata1a) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xa21) (h.ata1d) (by decide +kernel))
    (SiteRange.one (b := 0xa24) (h.ata21) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xa2b) (h.ata24) (by decide +kernel))
    (SiteRange.one (b := 0xa2d) (h.ata2b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xa30) (h.ata2d) (by decide +kernel))
    (SiteRange.one (b := 0xa37) (h.ata30) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xa3a) (h.ata37) (by decide +kernel))
    (SiteRange.one (b := 0xa3c) (h.ata3a) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xa40) (h.ata3c) (by decide +kernel))
    (SiteRange.one (b := 0xa44) (h.ata40) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xa48) (h.ata44) (by decide +kernel))
    (SiteRange.one (b := 0xa4c) (h.ata48) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xa4f) (h.ata4c) (by decide +kernel))
    (SiteRange.one (b := 0xa52) (h.ata4f) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xa54) (h.ata52) (by decide +kernel))
    (SiteRange.one (b := 0xa57) (h.ata54) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xa5e) (h.ata57) (by decide +kernel))
    (SiteRange.one (b := 0xa61) (h.ata5e) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xa68) (h.ata61) (by decide +kernel))
    (SiteRange.one (b := 0xa6f) (h.ata68) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xa73) (h.ata6f) (by decide +kernel))
    (SiteRange.one (b := 0xa75) (h.ata73) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xa7c) (h.ata75) (by decide +kernel))
    (SiteRange.one (b := 0xa7e) (h.ata7c) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xa81) (h.ata7e) (by decide +kernel))
    (SiteRange.one (b := 0xa88) (h.ata81) (by decide +kernel)))))))

structure PollA88Sites (r : KernelRun) (t : Nat) : Prop where
  ata88 : ExecutesSite r t 0xa88
  ata92 : ExecutesSite r t 0xa92
  ata94 : ExecutesSite r t 0xa94
  ata9b : ExecutesSite r t 0xa9b
  ataa1 : ExecutesSite r t 0xaa1
  ataa6 : ExecutesSite r t 0xaa6
  ataa8 : ExecutesSite r t 0xaa8
  ataaa : ExecutesSite r t 0xaaa
  ataaf : ExecutesSite r t 0xaaf
  atab1 : ExecutesSite r t 0xab1
  atab7 : ExecutesSite r t 0xab7
  atab9 : ExecutesSite r t 0xab9
  atabf : ExecutesSite r t 0xabf
  atac5 : ExecutesSite r t 0xac5
  atacb : ExecutesSite r t 0xacb
  atad0 : ExecutesSite r t 0xad0
  atad7 : ExecutesSite r t 0xad7
  atadd : ExecutesSite r t 0xadd
  atae3 : ExecutesSite r t 0xae3
  atae6 : ExecutesSite r t 0xae6
  ataec : ExecutesSite r t 0xaec
  ataef : ExecutesSite r t 0xaef
  ataf1 : ExecutesSite r t 0xaf1
  ataf8 : ExecutesSite r t 0xaf8
  atafa : ExecutesSite r t 0xafa
  atb01 : ExecutesSite r t 0xb01
  atb03 : ExecutesSite r t 0xb03
  atb0a : ExecutesSite r t 0xb0a
  atb11 : ExecutesSite r t 0xb11
  atb1b : ExecutesSite r t 0xb1b
  atb20 : ExecutesSite r t 0xb20
  atb24 : ExecutesSite r t 0xb24

theorem PollA88Sites.range {r : KernelRun} {t : Nat} (h : PollA88Sites r t) :
    SiteRange r t 0xa88 0xb25 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xa92) (h.ata88) (by decide +kernel))
    (SiteRange.one (b := 0xa94) (h.ata92) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xa9b) (h.ata94) (by decide +kernel))
    (SiteRange.one (b := 0xaa1) (h.ata9b) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xaa6) (h.ataa1) (by decide +kernel))
    (SiteRange.one (b := 0xaa8) (h.ataa6) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xaaa) (h.ataa8) (by decide +kernel))
    (SiteRange.one (b := 0xaaf) (h.ataaa) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xab1) (h.ataaf) (by decide +kernel))
    (SiteRange.one (b := 0xab7) (h.atab1) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xab9) (h.atab7) (by decide +kernel))
    (SiteRange.one (b := 0xabf) (h.atab9) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xac5) (h.atabf) (by decide +kernel))
    (SiteRange.one (b := 0xacb) (h.atac5) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xad0) (h.atacb) (by decide +kernel))
    (SiteRange.one (b := 0xad7) (h.atad0) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xadd) (h.atad7) (by decide +kernel))
    (SiteRange.one (b := 0xae3) (h.atadd) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xae6) (h.atae3) (by decide +kernel))
    (SiteRange.one (b := 0xaec) (h.atae6) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xaef) (h.ataec) (by decide +kernel))
    (SiteRange.one (b := 0xaf1) (h.ataef) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xaf8) (h.ataf1) (by decide +kernel))
    (SiteRange.one (b := 0xafa) (h.ataf8) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb01) (h.atafa) (by decide +kernel))
    (SiteRange.one (b := 0xb03) (h.atb01) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb0a) (h.atb03) (by decide +kernel))
    (SiteRange.one (b := 0xb11) (h.atb0a) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb1b) (h.atb11) (by decide +kernel))
    (SiteRange.one (b := 0xb20) (h.atb1b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb24) (h.atb20) (by decide +kernel))
    (SiteRange.one (b := 0xb25) (h.atb24) (by decide +kernel)))))))

structure PollB25Sites (r : KernelRun) (t : Nat) : Prop where
  atb25 : ExecutesSite r t 0xb25
  atb27 : ExecutesSite r t 0xb27
  atb29 : ExecutesSite r t 0xb29
  atb2b : ExecutesSite r t 0xb2b
  atb2d : ExecutesSite r t 0xb2d
  atb2e : ExecutesSite r t 0xb2e
  atb2f : ExecutesSite r t 0xb2f
  atb36 : ExecutesSite r t 0xb36
  atb3c : ExecutesSite r t 0xb3c
  atb42 : ExecutesSite r t 0xb42
  atb49 : ExecutesSite r t 0xb49
  atb4c : ExecutesSite r t 0xb4c
  atb51 : ExecutesSite r t 0xb51
  atb54 : ExecutesSite r t 0xb54
  atb58 : ExecutesSite r t 0xb58
  atb5f : ExecutesSite r t 0xb5f
  atb64 : ExecutesSite r t 0xb64
  atb6b : ExecutesSite r t 0xb6b
  atb72 : ExecutesSite r t 0xb72
  atb77 : ExecutesSite r t 0xb77
  atb79 : ExecutesSite r t 0xb79
  atb7b : ExecutesSite r t 0xb7b
  atb7f : ExecutesSite r t 0xb7f
  atb80 : ExecutesSite r t 0xb80
  atb82 : ExecutesSite r t 0xb82
  atb84 : ExecutesSite r t 0xb84
  atb86 : ExecutesSite r t 0xb86
  atb88 : ExecutesSite r t 0xb88
  atb89 : ExecutesSite r t 0xb89
  atb8e : ExecutesSite r t 0xb8e
  atb95 : ExecutesSite r t 0xb95
  atb9a : ExecutesSite r t 0xb9a
  atba1 : ExecutesSite r t 0xba1

theorem PollB25Sites.range {r : KernelRun} {t : Nat} (h : PollB25Sites r t) :
    SiteRange r t 0xb25 0xba6 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb27) (h.atb25) (by decide +kernel))
    (SiteRange.one (b := 0xb29) (h.atb27) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb2b) (h.atb29) (by decide +kernel))
    (SiteRange.one (b := 0xb2d) (h.atb2b) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb2e) (h.atb2d) (by decide +kernel))
    (SiteRange.one (b := 0xb2f) (h.atb2e) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb36) (h.atb2f) (by decide +kernel))
    (SiteRange.one (b := 0xb3c) (h.atb36) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb42) (h.atb3c) (by decide +kernel))
    (SiteRange.one (b := 0xb49) (h.atb42) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb4c) (h.atb49) (by decide +kernel))
    (SiteRange.one (b := 0xb51) (h.atb4c) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb54) (h.atb51) (by decide +kernel))
    (SiteRange.one (b := 0xb58) (h.atb54) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb5f) (h.atb58) (by decide +kernel))
    (SiteRange.one (b := 0xb64) (h.atb5f) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb6b) (h.atb64) (by decide +kernel))
    (SiteRange.one (b := 0xb72) (h.atb6b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb77) (h.atb72) (by decide +kernel))
    (SiteRange.one (b := 0xb79) (h.atb77) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb7b) (h.atb79) (by decide +kernel))
    (SiteRange.one (b := 0xb7f) (h.atb7b) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb80) (h.atb7f) (by decide +kernel))
    (SiteRange.one (b := 0xb82) (h.atb80) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb84) (h.atb82) (by decide +kernel))
    (SiteRange.one (b := 0xb86) (h.atb84) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb88) (h.atb86) (by decide +kernel))
    (SiteRange.one (b := 0xb89) (h.atb88) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0xb8e) (h.atb89) (by decide +kernel))
    (SiteRange.one (b := 0xb95) (h.atb8e) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0xb9a) (h.atb95) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0xba1) (h.atb9a) (by decide +kernel))
    (SiteRange.one (b := 0xba6) (h.atba1) (by decide +kernel))))))))

structure PollSites (r : KernelRun) (t : Nat) : Prop where
  block75d : Poll75DSites r t
  block7e4 : Poll7E4Sites r t
  block87c : Poll87CSites r t
  block904 : Poll904Sites r t
  block974 : Poll974Sites r t
  block9e9 : Poll9E9Sites r t
  block9fe : Poll9FESites r t
  blocka88 : PollA88Sites r t
  blockb25 : PollB25Sites r t

theorem PollSites.forms
    (sites : ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t → PollSites r t) :
    PollForms := by
  intro r k t p view
  have h := sites p view
  exact ⟨(h.block75d.range.join h.block7e4.range).join
      (h.block87c.range.join (h.block904.range.join h.block974.range)),
    (h.block9e9.range.join h.block9fe.range).join
      (h.blocka88.range.join h.blockb25.range)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
