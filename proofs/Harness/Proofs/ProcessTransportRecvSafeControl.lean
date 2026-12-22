import Harness.Proofs.HighMainCertDepthPath
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessScrubWrite
import Harness.Proofs.ProcessTransportRecvStep
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {top higher limit : Nat}

structure KeptWalk (top limit : Nat) (s t : X86.State σ) : Prop where
  safe : ProtectedWalk (zone := SiteScope.noFill) s t
  stable : StableWalk top s t
  depth : DepthWalk limit s t

theorem KeptWalk.walk (a : KeptWalk top limit s t) : CertWalk (zone := SiteScope.all) s t :=
  CleanProtectedWalk.forgetWalk a.safe.walk

theorem KeptWalk.join (a : KeptWalk top limit s t) (b : KeptWalk top limit t u) :
    KeptWalk top limit s u :=
  ⟨a.safe.join b.safe, a.stable.join b.stable, a.depth.join b.depth⟩

theorem KeptWalk.mono (a : KeptWalk top limit s t) (le : top ≤ higher) :
    KeptWalk higher limit s t := ⟨a.safe, a.stable.mono le, a.depth⟩

theorem KeptWalk.raise (a : KeptWalk top limit s t) (le : limit ≤ higher) :
    KeptWalk top higher s t := ⟨a.safe, a.stable, a.depth.mono le⟩

theorem KeptWalk.follow (a : KeptWalk top (stackPtr s).toNat s t)
    (b : KeptWalk top (stackPtr t).toNat t u) (sp : stackPtr t = stackPtr s) :
    KeptWalk top (stackPtr s).toNat s u :=
  a.join (b.raise (Nat.le_of_eq (congrArg BitVec.toNat sp)))

theorem KeptWalk.reads {i : Nat} (p : DepthPath 0 s t i) :
    KeptWalk top (stackPtr s).toNat s t :=
  ⟨p.safe,p.stable.mono (Nat.zero_le _),p.depth⟩

theorem KeptWalk.still (step : CertStep s t) (mem : t.external = s.external)
    (target : ProtectedTarget t) : KeptWalk top (stackPtr s).toNat s t :=
  ⟨.one step (.still mem) target,.still step.next mem,.one step.next (Nat.le_refl _)⟩

theorem KeptWalk.store [DataModel σ] {lo hi : Nat} (step : CertStep s t)
    (keep : ProtectedWrite s t) (target : ProtectedTarget t)
    (change : Binary.Change s t lo hi) (bound : hi ≤ top) :
    KeptWalk top (stackPtr s).toNat s t :=
  ⟨.one step keep target,.change step.next change bound,.one step.next (Nat.le_refl _)⟩
end

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem protectedAddress {j : Nat} (ip : t.RIP = pcAt j)
    (ok : ProtectedOffset j := by decide) : ProtectedTarget t := by
  unfold ProtectedTarget
  rw [ip]
  exact ⟨ok.1,ok.2.1,fun eq => (ok.2.2 eq).elim⟩

theorem protectedNet {lo hi : Nat} (d : Binary.Change s t lo hi)
    (small : hi ≤ 0x100060130 := by decide)
    (off : (0x10002e000 ≤ lo ∧ hi ≤ 0x10002e030) ∨ 0x10002f280 ≤ lo := by decide) : ProtectedWrite s t := by
  exact ⟨Code.preserve d (.inl (Nat.le_trans small (by decide)))
    (.inl (Nat.le_trans small (by decide))),LibFoot.GuestStore.outside d (by omega)⟩

theorem safeDispatch (p : At s 0xe06) (rd : DataReadable s 0x10002f2a8 8) :
    ∃ t, DepthPath 0 s t
      (if memLoad s.external 0x10002f2a8 64 = 0 then 0xe12 else 0xe56) ∧
      gpr t = setReg (gpr s) 0 (memLoad s.external 0x10002f2a8 64) := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := ope06 p.wide) 0xe0d 0
    (memLoad s.external 0x10002f2a8 64) (pinnede06 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := ope0d p.wide) 0xe10
    (pinnede0d p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := ope10 p.wide) 0xe56 0xe12 5
    (pinnede10 p.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status b).ZF = ((gpr a 0 &&& gpr a 0) == 0) := e.flags.2.2.2.1
  have val : gpr a 0 = memLoad s.external 0x10002f2a8 64 := by rw [ga]; rfl
  rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self,val] at pt
  exact ⟨t,by simpa using pt,gt.trans (gb.trans ga)⟩

omit [DataModel σ] in
theorem safeSelectCount (p : At s 0xe56) :
    ∃ t, DepthPath 0 s t 0xe60 ∧ Keep s t [3] ∧
      (gpr t 3).toNat = min (gpr s 0).toNat (gpr s 15).toNat := by
  obtain ⟨a,pa,ga,ea⟩ := (DepthPath.start (top := 0) p).plain (op := ope56 p.wide) 0xe59 (pinnede56 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := DepthPath.editEffect (op := ope59 p.wide) pa 0xe5c 3 (gpr a 15)
    (pinnede59 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := ope5c p.wide) 0xe60 3
    (if CoreTransfer.cond b 2 then gpr b 0 else gpr b 3) (pinnede5c p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 15) := sameFlags ea.flags
  have copy : CoreTransfer.status b = CoreTransfer.status a :=
    eb.agrees.agree .flags (by change _ ∉ [Component.reg 3,.rip]; decide) rfl
  refine ⟨t,pt,?_,?_⟩
  · intro j free
    simp only [List.mem_singleton] at free
    rw [gt,gb,ga]
    simp only [setReg,free,ite_false]
  rw [CoreTransfer.cond,condHolds_2,copy,f,Refine.cmpSpec_CF] at gt
  rw [gt,gb,ga]
  change (if decide ((gpr s 0).toNat < (gpr s 15).toNat) then gpr s 0 else gpr s 15).toNat = _
  by_cases lt : (gpr s 0).toNat < (gpr s 15).toNat
  · rw [ite_eq_left (decide_eq_true lt),Nat.min_eq_left (Nat.le_of_lt lt)]
  · rw [ite_eq_right (by rw [decide_eq_false lt]; decide),Nat.min_eq_right (Nat.le_of_not_gt lt)]

theorem safeLoadHead (p : At s 0xe60) (rd : DataReadable s 0x10002f2b0 8) :
    ∃ t, DepthPath 0 s t (if gpr s 15 = 0 then 0xe8b else 0xe6c) ∧
      gpr t = setReg (gpr s) 1 (memLoad s.external 0x10002f2b0 64) := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := ope60 p.wide) 0xe67 1
    (memLoad s.external 0x10002f2b0 64) (pinnede60 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := ope67 p.wide) 0xe6a
    (pinnede67 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := ope6a p.wide) 0xe8b 0xe6c 4
    (pinnede6a p.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status b).ZF = ((gpr a 15 &&& gpr a 15) == 0) := e.flags.2.2.2.1
  have val : gpr a 15 = gpr s 15 := by rw [ga]; rfl
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,val] at pt
  exact ⟨t,by simpa using pt,gt.trans (gb.trans ga)⟩

omit [DataModel σ] in
theorem safeStartCopy (p : At s 0xe6c) :
    ∃ t, DepthPath 0 s t 0xe75 ∧ gpr t = setReg (setReg (gpr s) 2 0) 6 0x10004f320 := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := ope6c p.wide) 0xe6e 2
    ((dword s 2 ^^^ dword s 2).setWidth 64) (pinnede6c p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := ope6e p.wide) 0xe75 6 0x10004f320
    (pinnede6e p.wide) pa.ip rfl rfl
  rw [BitVec.xor_self] at ga
  exact ⟨t,pt,by rw [gt,ga]; rfl⟩

theorem safeEmptyRing (p : At s 0xe12) (rd : DataReadable s 0x10002f2c4 4) :
    ∃ t, DepthPath 0 s t (checkState (memLoad s.external 0x10002f2c4 32)) ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x10002f2c4 32).setWidth 64) := by
  let v := memLoad s.external 0x10002f2c4 32
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := ope12 p.wide) 0xe18 0
    (v.setWidth 64) (pinnede12 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := ope18 p.wide) 0xe1b (pinnede18 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := ope1b p.wide) 0xed8 0xe21 4
    (pinnede1b p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (dword a 0) 3 := sameFlags eb.flags
  have va : dword a 0 = v := by rw [dword,ga]; simp [setReg]
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,va] at pc
  by_cases fin : v = 3
  · refine ⟨c,?_,gc.trans (gb.trans ga)⟩
    rw [checkState,ite_eq_left fin]
    simpa [fin] using pc
  have start : DepthPath 0 s c 0xe21 := by
    rw [ite_eq_right (mt beq_iff_eq.mp fin)] at pc
    exact pc
  obtain ⟨d,pd,gd,ed⟩ := start.plain (op := ope21 p.wide) 0xe26 (pinnede21 p.wide)
    start.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := ope26 p.wide) 0xeda 0xe2c 4
    (pinnede26 p.wide) pd.ip rfl rfl
  have z : (CoreTransfer.status d).ZF = ((dword c 0 &&& 0xfffffffb) == 0) := ed.flags.2.2.2.1
  have vc : dword c 0 = v := by rw [dword,gc,gb]; exact va
  rw [CoreTransfer.cond,condHolds_4,z,vc] at pt
  refine ⟨t,?_,gt.trans (gd.trans (gc.trans (gb.trans ga)))⟩
  rw [checkState,ite_eq_right fin]
  by_cases bad : v &&& 0xfffffffb = 0
  · rw [ite_eq_left (beq_iff_eq.mpr bad)] at pt
    rw [ite_eq_left bad]
    exact pt
  · rw [ite_eq_right (mt beq_iff_eq.mp bad)] at pt
    rw [ite_eq_right bad]
    exact pt

omit [DataModel σ] in
theorem safeEof (p : At s 0xed8) :
    ∃ t, DepthPath 0 s t 0xeda ∧ gpr t = setReg (gpr s) 3 0 := by
  obtain ⟨t,pt,gt⟩ := (DepthPath.start (top := 0) p).edit (op := oped8 p.wide) 0xeda 3
    ((dword s 3 ^^^ dword s 3).setWidth 64) (pinneded8 p.wide) p.ip rfl rfl
  rw [BitVec.xor_self] at gt
  exact ⟨t,pt,gt⟩

theorem safeAfterPoll (p : At s 0xe31) :
    ∃ t, DepthPath 0 s t (if (dword s 0).msb then 0xeda else 0xe39) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (DepthPath.start (top := 0) p).plain (op := ope31 p.wide) 0xe33
    (pinnede31 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := ope33 p.wide) 0xeda 0xe39 8
    (pinnede33 p.wide) pa.ip rfl rfl
  have sign : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb :=
    e.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sign,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem safeAfterClock (p : At s 0xe3e) :
    ∃ t, DepthPath 0 s t (if (gpr s 0).toNat < (gpr s 12).toNat then 0xe06 else 0xe43) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (DepthPath.start (top := 0) p).plain (op := ope3e p.wide) 0xe41
    (pinnede3e p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := ope41 p.wide) 0xe06 0xe43 2
    (pinnede41 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 12) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF] at pt
  exact ⟨t,by simpa using pt,gt.trans ga⟩

theorem safeExpired [StackModel σ] [Separate σ] (p : At s 0xe43) (w : DataWritable s 0x10002e000 8) :
    ∃ t, KeptWalk 0x100060130 (stackPtr s).toNat s t ∧ At t 0xeda ∧ Binary.Change s t 0x10002e000 0x10002e008 ∧
      memLoad t.external 0x10002e000 64 = 0x1000273d1 ∧ gpr t = setReg (gpr s) 0 0x1000273d1 := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := ope43 p.wide) 0xe4a 0 0x1000273d1
    (pinnede43 p.wide) p.ip rfl rfl
  have first : Binary.Change s a 0x10002e000 0x10002e008 := .still pa.mem
  have wa := first.write w
  obtain ⟨b,pb,st⟩ := packetStore pa.toAt (op := ope4a p.wide) 0xe51 0x10002e000 (gpr a 0)
    wa (by decide) (pinnede4a p.wide) ⟨pa.ip,wa⟩ rfl rfl
  obtain ⟨t,pt,gt,_⟩ := (DepthPath.start (top := 0) pb).plain (op := ope51 p.wide) 0xeda
    (pinnede51 p.wide) pb.ip rfl rfl
  refine ⟨t,(KeptWalk.reads pa).follow ((KeptWalk.store st.cert
    (protectedNet st.change) (protectedAddress pb.ip) st.change (by decide)).follow (.reads pt)
      (congrFun st.regs 4)) pa.sp,pt.toAt,
    (first.then st.change).then (.still pt.mem),?_,gt.trans (st.regs.trans ga)⟩
  rw [pt.mem,readBack st.toPutBlock (by decide) (by decide),ga]
  rfl

local notation "Fr" => Launch.Machine.Frame
variable {n : Nat} {vs : List Word}

theorem safeClassify (frame : Fr s 0xe06 n vs) (m : GlobalAccess s) :
    ∃ t, KeptWalk 0 (stackPtr s).toNat s t ∧ t.external = s.external ∧ Keep s t [0,3] ∧
      ((Fr t 0xe56 n vs ∧ gpr t 0 = memLoad t.external Global.rcv_len 64 ∧ gpr t 0 ≠ 0) ∨
        (Fr t 0xe2c n vs ∧ gpr t 3 = gpr s 3 ∧ memLoad t.external Global.state 32 ≠ 4) ∨
        (Fr t 0xeda n vs ∧ (gpr t 3 = 0 ∨ gpr t 3 = gpr s 3))) := by
  have h : Http.Cpu.At s 0xe06 := ⟨frame.mapped,frame.ready,frame.wide,frame.rip⟩
  obtain ⟨a,pa,ga⟩ := safeDispatch h (m.read (by decide))
  have cast {t : X86.State σ} {j : Nat} (p : DepthPath 0 s t j) (k : Keep s t [0,3]) :
      Fr t j n vs :=
    ⟨p.mapped,frame.wide,p.ready,p.ip,frame.bank.same (k 4 (by decide)) p.mem⟩
  split at pa
  · obtain ⟨b,pb,gb⟩ := safeEmptyRing pa.toAt ((m.same pa.mem).read (by decide))
    have k : Keep s b [0,3] := by
      intro r free
      have ne : r ≠ 0 := fun e => free (by simp [e])
      rw [gb,ga,setReg,ite_eq_right ne,setReg,ite_eq_right ne]
    have bx : gpr b 3 = gpr s 3 := by rw [gb,ga]; rfl
    unfold checkState at pb
    split at pb
    · obtain ⟨t,pt,gt⟩ := safeEof pb.toAt
      have keep : Keep s t [0,3] := by
        intro r free
        have ne : r ≠ 3 := fun e => free (by simp [e])
        rw [gt,setReg,ite_eq_right ne,k _ free]
      have path := pa.join (pb.join pt)
      exact ⟨t,.reads path,path.mem,keep,.inr (.inr ⟨cast path keep,.inl (by rw [gt]; rfl)⟩)⟩
    split at pb
    · have path := pa.join pb
      exact ⟨b,.reads path,path.mem,k,.inr (.inr ⟨cast path k,.inr bx⟩)⟩
    · rename_i alive
      have path := pa.join pb
      refine ⟨b,.reads path,path.mem,k,.inr (.inl ⟨cast path k,bx,?_⟩)⟩
      intro dead
      rw [pb.mem,Global.state] at dead
      rw [dead] at alive
      exact alive (by decide)
  · rename_i nonempty
    have k : Keep s a [0,3] := by
      intro r free
      have ne : r ≠ 0 := fun e => free (by simp [e])
      rw [ga,setReg,ite_eq_right ne]
    exact ⟨a,.reads pa,pa.mem,k,.inl ⟨cast pa k,by rw [ga,pa.mem]; rfl,by rw [ga]; exact nonempty⟩⟩

theorem safeWindowArguments (p : At s 0xec2) (rd : DataReadable s 0x10002f2bc 4) :
    ∃ t, DepthPath 0 s t 0xed1 ∧ gpr t 7 = sndNxt s ∧ gpr t 6 = 16 ∧
      gpr t 2 = 0 ∧ gpr t 1 = 0 ∧ Keep s t [1,2,6,7] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opec2 p.wide) 0xec8 7 (sndNxt s)
    (pinnedec2 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opec8 p.wide) 0xecd 6 16
    (pinnedec8 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opecd p.wide) 0xecf 2
    ((dword b 2 ^^^ dword b 2).setWidth 64) (pinnedecd p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := opecf p.wide) 0xed1 1
    ((dword c 1 ^^^ dword c 1).setWidth 64) (pinnedecf p.wide) pc.ip rfl rfl
  rw [BitVec.xor_self] at gc gt
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · rw [gt,gc,gb,ga]; rfl
  · rw [gt,gc,gb]; rfl
  · rw [gt,gc]; rfl
  · rw [gt]; rfl
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gc,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

theorem safeWindowChecks (p : At s 0xea4) :
    ∃ t, (DepthPath 0 s t 0xeda ∨ DepthPath 0 s t 0xec2) ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opea4 p.wide) 0xeaa 0
    (gpr s 0 + 0xffffffffffff05b3) (pinnedea4 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := opeaa p.wide) 0xeb0 (pinnedeaa p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := opeb0 p.wide) 0xeda 0xeb2 7
    (pinnedeb0 p.wide) pb.ip rfl rfl
  have keep : Keep s c [0,1] := by
    intro j free
    have nz : j ≠ 0 := fun h => free (by simp [h])
    rw [gc,gb,ga]
    simp only [setReg,nz,ite_false]
  split at pc
  · exact ⟨c,.inl pc,keep⟩
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opeb2 p.wide) 0xeb9 1
    (gpr c 1 + 0xfffffffffffeffff) (pinnedeb2 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,_⟩ := pd.plain (op := opeb9 p.wide) 0xec0 (pinnedeb9 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := opec0 p.wide) 0xeda 0xec2 3
    (pinnedec0 p.wide) pe.ip rfl rfl
  refine ⟨t,?_,?_⟩
  · split at pt
    · exact .inl pt
    · exact .inr pt
  intro j free
  have ne : j ≠ 1 := fun h => free (by simp [h])
  rw [gt,ge,gd]
  simpa only [setReg,ne,ite_false] using keep j free

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
