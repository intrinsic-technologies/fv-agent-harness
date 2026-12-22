import Harness.Proofs.ServiceLaunchFrame

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

def eraseCode : Region :=
  ⟨0x18cc,[0x55,0x48,0x89,0xe5,0x48,0x85,0xf6,0x74,0x0e,0x31,0xc0,0xc6,0x04,0x07,0x00,0x48,0xff,0xc0,0x48,0x39,0xc6,0x75,0xf4,0x5d,0xc3]⟩

omit [Bindings] in
theorem erasePin : eraseCode.found ServiceElf.image := sectionAt (by decide +kernel)

theorem at18cd (h : Cursor eraseCode origin s 0x18cd) :
    ∃ t, Cursor eraseCode origin t 0x18d0 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0x18d0
    (mov_r64_r64_effect_step 0x1000018cd 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000018cd 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

theorem at18d0 (h : Cursor eraseCode origin s 0x18d0) :
    ∃ t, Cursor eraseCode origin t 0x18d3 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 6 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x18d3
    (test_r64_r64_effect_step 0x1000018d0 0x48 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000018d0 0x48 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((gpr s 6 &&& gpr s 6) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at18d3 [DataModel σ] (h : Cursor eraseCode origin s 0x18d3) :
    ∃ t, Cursor eraseCode origin t (if cond s 4 then 0x18e3 else 0x18d5) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x18e3 else 0x18d5)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018d3) (jcc_rel8_effect_step 0x1000018d3 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018d3) (jcc_rel8_effect_exact 0x1000018d3 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 4 then pcAt 0x18e3 else pcAt 0x18d5) = _
        cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at18d5 (h : Cursor eraseCode origin s 0x18d5) :
    ∃ t, Cursor eraseCode origin t 0x18d7 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x18d7
    (xor_r32_r32_effect_step 0x1000018d5 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000018d5 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at18db (h : Cursor eraseCode origin s 0x18db) :
    ∃ t, Cursor eraseCode origin t 0x18de ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x18de
    (inc_r64_effect_step 0x1000018db 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000018db 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at18de (h : Cursor eraseCode origin s 0x18de) :
    ∃ t, Cursor eraseCode origin t 0x18e1 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 6) == (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := exec h 0x18e1
    (cmp_r64_r64_effect_step 0x1000018de 0x48 0xc6 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000018de 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 6) (gpr s 0) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

theorem at18e1 [DataModel σ] (h : Cursor eraseCode origin s 0x18e1) :
    ∃ t, Cursor eraseCode origin t (if cond s 5 then 0x18d7 else 0x18e3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x18d7 else 0x18e3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000018e1) (jcc_rel8_effect_step 0x1000018e1 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000018e1) (jcc_rel8_effect_exact 0x1000018e1 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl
    (by change (if cond s 5 then pcAt 0x18d7 else pcAt 0x18e3) = _
        cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable [DataModel σ] {i j n lo hi : Nat} {x : Word} {vs : List Word}
  {k : Nat} {ra v : Word}

theorem at18d7 (h : Binary.Site eraseCode s 0x18d7) (w : DataWritable s (gpr s 7 + (gpr s 0 <<< 0) + 0) 1) :
    ∃ t, PutByte s t 0x18db (gpr s 7 + (gpr s 0 <<< 0) + 0) (0) := by
  refine put h 0x18db w (0)
    (mov_m8_imm8_effect_step_data 0x1000018d7 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_effect_exact_data 0x1000018d7 (.sib 7 (some 0) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8Effect,storeResult]; rfl) rfl (fun _ e r => e.agrees.agree (.reg r)
      (by simp [movM8Imm8Effect]) rfl)

def nextPc (n i : Nat) := if i = n then 0x18e3 else 0x18d7

structure Wiping (orig : X86.State σ) (x : Word) (n : Nat)
    (vs : List Word) (i : Nat) (s : X86.State σ) : Prop where
  pos : Frame s (nextPc n i) 0 vs
  saved : Keep orig s [0,5]
  atIndex : i < n → gpr s 0 = BitVec.ofNat 64 i
  address : gpr s 7 = x
  length : (gpr s 6).toNat = n

theorem startLoop (code : eraseCode.found ServiceElf.image) (p : Frame s 0x18cd 0 vs)
    (dst : gpr s 7 = x) (len : (gpr s 6).toNat = n) :
    ∃ t, Cursor eraseCode s t (nextPc n 0) ∧ Wiping s x n vs 0 t := by
  obtain ⟨a,ha,ea⟩ := at18cd (p.site code).start
  obtain ⟨b,hb,eb,z⟩ := at18d0 ha
  obtain ⟨d,hd,ed⟩ := at18d3 hb
  have guard : (gpr a 6 == 0) = decide (n = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,ea]
    exact iff_of_eq (congrArg (fun x => x = 0) len)
  have keep : Keep s d [0,5] := by
    intro j off
    simp at off
    rw [ed,eb,ea]
    simp [setReg,off.2]
  rw [z,guard] at hd
  by_cases nil : n = 0
  · have pc : nextPc n 0 = 0x18e3 := by simp [nextPc,nil]
    rw [decide_eq_true nil] at hd
    rw [pc]
    have current : Frame d (nextPc n 0) 0 vs := by
      rw [pc]; exact p.readOnly hd (keep 4 (by decide))
    exact ⟨d,hd,current,keep,fun h => False.elim (by omega),(keep 7 (by decide)).trans dst,
      by rw [keep 6 (by decide),len]⟩
  rw [decide_eq_false nil] at hd
  obtain ⟨e,he,ee⟩ := at18d5 hd
  have k : Keep s e [0,5] := by
    intro j off
    have ne : j ≠ 0 := fun eq => off (eq.symm ▸ List.mem_cons_self)
    rw [ee]
    simp only [setReg,ne,↓reduceIte]
    exact keep _ off
  have pc : nextPc n 0 = 0x18d7 := by unfold nextPc; exact ite_eq_right (Ne.symm nil)
  have j : Cursor eraseCode s e (nextPc n 0) := by rw [pc]; exact he
  exact ⟨e,j,p.readOnly j (k 4 (by decide)),k,fun _ => by rw [ee,BitVec.xor_self]; rfl,
    (k 7 (by decide)).trans dst,by rw [k 6 (by decide),len]⟩

omit [Bindings] in
theorem selectPc (n i : Nat) (x : Word) (len : x.toNat = n) (bound : i < n) :
    (if !(x == BitVec.ofNat 64 (i+1)) then 0x18d7 else 0x18e3 : Nat) = nextPc n (i+1) := by
  have upper := x.isLt
  have eq : (x == BitVec.ofNat 64 (i+1)) = decide (i+1 = n) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj,decide_eq_true_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),len,eq_comm]
  rw [eq]; simp [nextPc]

variable [Separate σ]

theorem iteration (code : eraseCode.found ServiceElf.image) (p : Wiping origin x n vs i s)
    (space : WritableRange s x n) (cut : textEnd ≤ x.toNat) (lt : i < n)
    (away : x.toNat+n ≤ (stackPtr origin).toNat ∨ (stackPtr origin).toNat+8*vs.length ≤ x.toNat) :
    ∃ t, ByteStep eraseCode s t (bump x i) 0 ∧ Wiping origin x n vs (i+1) t := by
  have pos := p.pos
  rw [nextPc,ite_eq_right (Nat.ne_of_lt lt)] at pos
  have addr : gpr s 7 + (gpr s 0 <<< 0) + 0 = bump x i := by
    rw [p.address,p.atIndex lt,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨a,st⟩ := at18d7 (pos.site code) (by rw [addr]; exact space.bytes i lt)
  rw [addr] at st
  have sp : stackPtr s = stackPtr origin := p.saved 4 (by decide)
  have pa := Frame.afterByte pos st space lt cut (by rw [sp]; exact away)
  obtain ⟨b,hb,eb⟩ := at18db (pa.site code).start
  obtain ⟨d,hd,ed,f⟩ := at18de hb
  obtain ⟨t,ht,et⟩ := at18e1 hd
  have next : gpr b 0 = BitVec.ofNat 64 (i+1) := by
    rw [eb,st.regs,p.atIndex lt]
    exact (BitVec.ofNat_add _ _).symm
  have len : (gpr b 6).toNat = n := by rw [eb,st.regs]; exact p.length
  rw [f,next,selectPc n i _ len lt] at ht
  have keep : Keep s t [0] := by
    intro r off
    have ne : r ≠ 0 := by simpa using off
    rw [et,ed,eb,st.regs]
    simp only [setReg,ne,↓reduceIte]
  have saved : Keep origin t [0,5] :=
    fun r ok => (keep r (fun bad => ok (by simp at bad; simp [bad]))).trans (p.saved r ok)
  exact ⟨t,st.between (pos.site code).start ht rfl,
    pa.readOnly ht (by change gpr t 4 = _; rw [keep 4 (by decide)]; exact (congrFun st.regs 4).symm),
    saved,fun _ => by rw [et,ed,next],(keep 7 (by decide)).trans p.address,
    by rw [keep 6 (by decide)]; exact p.length⟩

theorem storeLoop (code : eraseCode.found ServiceElf.image) (p : Wiping origin x n vs 0 s)
    (space : WritableRange s x n) (cut : textEnd ≤ x.toNat)
    (away : x.toNat+n ≤ (stackPtr origin).toNat ∨ (stackPtr origin).toNat+8*vs.length ≤ x.toNat) :
    ∃ t, LocalPath eraseCode s t ∧ Wiping origin x n vs n t ∧
      Binary.Change s t x.toNat (x.toNat+n) ∧ Resident t.external x (List.replicate n 0) := by
  have full := fillBytes eraseCode (List.replicate n 0) (Wiping origin x n vs)
    (x := x) (by rw [List.length_replicate]; exact space) p
  simp only [List.length_replicate,List.getElem_replicate] at full
  exact full (fun i lt a state ch => iteration code state (space.move ch) cut lt away)

variable [StackModel σ]

omit [Separate σ] in
theorem restore18e3 (f : eraseCode.found ServiceElf.image) (p : Frame s 0x18e3 n (v::vs)) :
    ∃ t, Frame t 0x18e4 0 vs ∧ Restored s t 5 v :=
  popFrame (c := eraseCode) p f 0x18e4 5 1
    (pop_r64_effect_step_data 0x1000018e3 0x5d (by unfold PopOpcode; decide) (by decide))
    (pop_r64_effect_exact_data 0x1000018e3 0x5d (by unfold PopOpcode; decide)) rfl rfl rfl

theorem erase_machine_precise
    (p : Frame s 0x18cc 1 [ra]) (target : ra.toNat < memoryLimit σ)
    (space : WritableRange s x n) (cut : textEnd ≤ x.toNat)
    (apart : x.toNat + n +8 ≤ (stackPtr s).toNat ∨ (stackPtr s).toNat+8 ≤ x.toNat)
    (dst : gpr s 7 = x) (len : (gpr s 6).toNat = n) :
    ∃ t, LocalPath eraseCode s t ∧ Wiped s t x n ∧
      ∃ a, Binary.Change s a ((stackPtr s).toNat-8) (stackPtr s).toNat ∧
        Binary.Change a t x.toNat (x.toNat+n) := by
  have code := erasePin
  obtain ⟨a,push⟩ := (p.site code).pushReg p.bank.room 0x18cd 5 1
    (push_r64_effect_step_data 0x1000018cc 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000018cc 0x55 (by decide)) rfl rfl rfl
  obtain ⟨pa,sa⟩ := pushFrameStep p push.step push.ready push.rip push.keep push.sp push.slot push.mem
  have addr : (pushAddr s).toNat = (stackPtr s).toNat-8 := by
    have lo : floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
    apply BitVec.toNat_sub_of_le
    change 8 ≤ (stackPtr s).toNat
    omega
  have exactStack : Binary.Change s a ((stackPtr s).toNat-8) (stackPtr s).toNat := by
    have low := (stackPtr s).isLt
    have lo : floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
    apply (Binary.store push.mem (by change (pushAddr s).toNat + 8 ≤ 2^64; omega)).expand
    · exact Nat.le_of_eq addr.symm
    · change (pushAddr s).toNat + 8 ≤ _
      omega
  obtain ⟨b,pb,initial⟩ := startLoop code pa ((sa.saved 7 (by decide)).trans dst)
    (by rw [sa.saved 6 (by decide),len])
  have ch : Binary.Change s b floor (stackPtr s).toNat := sa.delta.then (.still pb.mem)
  have distance : (stackPtr a).toNat + 8 = (stackPtr s).toNat := sa.rsp
  obtain ⟨d,pd,final,delta,bytes⟩ := storeLoop code initial (space.move ch) cut
    (by change x.toNat+n ≤ (stackPtr a).toNat ∨ (stackPtr a).toNat+8*2 ≤ x.toNat; omega)
  have pos := final.pos
  rw [nextPc,ite_eq_left rfl] at pos
  obtain ⟨e,pe,re⟩ := restore18e3 code pos
  obtain ⟨t,last⟩ := ret (pe.site code) pe.bank.used.1 (by rw [pe.bank.top]; exact target) rfl rfl
  have path := LocalPath.cons (by rw [Member,p.rip]; decide) sa.single
    (pb.route.join (pd.join (.cons (by rw [Member,pos.rip]; decide) re.step
      (.cons (by rw [Member,pe.rip]; decide) last.step (.nil _)))))
  have sp : stackPtr d = stackPtr a := final.saved 4 (by decide)
  have rsp : stackPtr e = stackPtr s := by rw [re.rsp,sp]; exact sa.one
  have kept : Kept s e := by
    intro j m
    by_cases bp : j = 5
    · subst j; exact re.set
    have ne := untouchedSP m
    have nz : j ≠ 0 := (show ∀ i ∈ preserved, i ≠ 0 by decide) j m
    exact (re.keep j (by simp; exact ⟨ne,bp⟩)).trans
      ((final.saved j (by simp; exact ⟨nz,bp⟩)).trans (singleKept sa.saved _ m))
  have same := last.mem.trans re.mem
  exact ⟨t,path,⟨last.ready,(last.rip.trans pe.bank.top).trans p.bank.top.symm,
    by rw [last.rsp,rsp],thenKept kept (singleKept last.keep),
    ⟨b,ch,delta.then (.still same)⟩,by rw [same]; exact bytes⟩,
    b,exactStack.then (.still pb.mem),delta.then (.still same)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
