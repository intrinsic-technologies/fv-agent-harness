import Harness.Proofs.Transfer.Segment
import Harness.Proofs.Transfer.Moves
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Pop.Triple

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable [DataModel σ]
variable {origin : X86.State σ}

def saves : List Reg := [3,12,13,14,15]

structure StackSpace (s : X86.State σ) : Prop where
  save : DataWritable s (pushAddr s) 8
  pop : DataReadable s (pushAddr s) 8
  ret : DataReadable s (stackPtr s) 8
  target : (stackTop s).toNat < memoryLimit σ
  disjoint : (pushR64Effect (pc 0) 1 5 s).AvoidsCells (codeRange (pcAt imageOffset) code) s.external

structure Frame (origin s : X86.State σ) : Prop where
  rsp : stackPtr s = pushAddr origin
  pop : DataReadable s (pushAddr origin) 8
  ret : DataReadable s (stackPtr origin) 8
  target : (stackTop origin).toNat < memoryLimit σ
  bp : memLoad s.external (pushAddr origin) 64 = gpr origin 5
  ra : memLoad s.external (stackPtr origin) 64 = stackTop origin
  regs : ∀ j ∈ saves, gpr s j = gpr origin j

theorem Frame.next {n i : Nat} {js : List Reg}
    (h : Frame origin s) (f : Segment s t n i js) (ok : js ⊆ 5 :: Scratch) :
    Frame origin t := by
  have keep := (f.frame_as ok).frame
  refine ⟨(show stackPtr t = stackPtr s from keep 4 (by decide)).trans h.rsp,
    h.pop.of_external_eq f.mem,h.ret.of_external_eq f.mem,h.target,?_,?_,?_⟩
  · rw [f.mem,h.bp]
  · rw [f.mem,h.ra]
  intro j hj
  exact (keep j ((show ∀ j ∈ saves, j ∉ 5 :: Scratch by decide) j hj)).trans (h.regs j hj)

private theorem readable {a x v : Word} (r : DataReadable s a 8)
    (m : t.external = memStore s.external x v) : DataReadable t a 8 := by
  refine ⟨r.low,?_⟩
  rw [m,memStore]
  suffices h : ∀ (ns : List Nat) (mem : σ), DataModel.Accessible .Memory_Read mem a 8 →
      DataModel.Accessible .Memory_Read (ns.foldl (fun mem i =>
        PhysicalMemory.write mem (x + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8*i))))
        mem) a 8 from h _ _ r.mem
  intro ns
  induction ns with
  | nil => exact fun _ h => h
  | cons _ _ ih => exact fun _ h => ih _ (DataModel.accessible_write _ _ h)

private theorem neighbor (m : σ) (x v : Word) :
    memLoad (memStore m x v) (x+8) 64 = memLoad m (x+8) 64 := by
  apply memLoad_congr
  intro i hi
  unfold memByte memStore
  suffices h : ∀ (ns : List Nat) (mem : σ), (∀ j ∈ ns, j < 8) →
      PhysicalMemory.read (ns.foldl (fun mem j =>
        PhysicalMemory.write mem (x + BitVec.ofNat 64 j) (UInt8.ofNat (v.toNat >>> (8*j))))
        mem) (x+8+BitVec.ofNat 64 i) = PhysicalMemory.read mem (x+8+BitVec.ofNat 64 i) by
    rw [h _ _ (by intro j hj; exact List.mem_range.mp hj)]
  intro ns
  induction ns with
  | nil => exact fun _ _ => rfl
  | cons j ns ih =>
    intro mem bound
    have hj := bound j List.mem_cons_self
    rw [List.foldl_cons,ih _ (fun k hk => bound k (List.mem_cons_of_mem _ hk)),
      DataModel.read_write_offset]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (8 : Word).toNat = 8 by rfl,
      Nat.mod_mod_of_dvd _ (show 4096 ∣ 2^64 by decide)]
    omega

variable [StackModel σ]

theorem spill (h : Here s 0) (room : StackSpace s) :
    ∃ t, Internal s t ∧ Here t 1 ∧ Frame s t ∧ Keep s t [4] ∧
      t.external = memStore s.external (pushAddr s) (gpr s 5) := by
  have text := h.part [0x55] rfl
  have ok : PushOpcode 0x55 := by unfold PushOpcode; decide
  have pre : DataPushPre (pc 0) s := ⟨h.ip,room.save⟩
  obtain ⟨t,step,ready,e⟩ := push_r64_effect_step_data (pc 0) 0x55 ok s h.ready text pre
  have m := push_r64_effect_exact_data (pc 0) 0x55 ok s h.ready text pre t step
  rw [pushR64Effect,pushEffect_applyWrites_external] at m
  change t.external = memStore s.external (pushAddr s) (gpr s 5) at m
  have keep : Keep s t [4] := by
    intro j ne
    exact e.agrees.agree (.reg j) (by simp; simpa using ne) rfl
  have bytes : StackUse s 0 :=
    ⟨fun _ => ⟨room.save.low,DataModel.accessible_present room.save.mem⟩,
      by simp,by simp⟩
  refine ⟨t,⟨⟨0,by decide,h,bytes⟩,step,.inr ⟨h.ip,m⟩⟩,⟨ready,e.rip,h.wide,e.codeIn_of_cells room.disjoint h.text⟩,
    ⟨e.writes.1,readable room.pop m,readable room.ret m,room.target,e.writes.2,?_,?_⟩,keep,m⟩
  · have a : pushAddr s + 8 = stackPtr s := BitVec.sub_add_cancel _ _
    have n := neighbor s.external (pushAddr s) (gpr s 5)
    rw [a] at n
    rw [m,n]; rfl
  · exact fun j hj => keep j ((show ∀ j ∈ saves, j ∉ ([4] : List Reg) by decide) j hj)

structure Returned (origin t : X86.State σ) (result : Word) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = stackTop origin
  rsp : stackPtr t = stackPtr origin + 8
  value : gpr t 0 = result
  rbp : gpr t 5 = gpr origin 5
  rest : ∀ j ∈ saves, gpr t j = gpr origin j

private theorem popBP (h : Here s 0x7a) (f : Frame origin s) :
    ∃ t, Internal s t ∧ Here t 0x7b ∧ stackPtr t = stackPtr origin ∧
      gpr t 5 = gpr origin 5 ∧ Keep s t [4,5] ∧ t.external = s.external := by
  have text := h.part [0x5d] rfl
  have ok : PopOpcode 0x5d := by unfold PopOpcode; decide
  have pre : DataPopPre (pc 0x7a) s := ⟨h.ip,by rw [f.rsp]; exact f.pop⟩
  obtain ⟨t,step,ready,e⟩ := pop_r64_effect_step_data (pc 0x7a) 0x5d ok (by decide) s h.ready text pre
  have m : t.external = s.external :=
    pop_r64_effect_exact_data (pc 0x7a) 0x5d ok s h.ready text pre t step
  have bytes : StackUse s 0x7a :=
    ⟨by simp,fun _ => ⟨pre.2.low,DataModel.accessible_present pre.2.mem⟩,by simp⟩
  refine ⟨t,⟨⟨0x7a,by decide,h,bytes⟩,step,.inl m⟩,⟨ready,e.rip,h.wide,CodeIn.of_external_eq m h.text⟩,?_,?_,?_,m⟩
  · have sp : stackPtr t = stackPtr s + 8 := e.writes.2
    rw [sp,f.rsp,pushAddr,BitVec.sub_add_cancel]
  · have bp : gpr t 5 = memLoad s.external (stackPtr s) 64 := e.writes.1
    rw [bp,f.rsp,f.bp]
  · intro j ne
    exact e.agrees.agree (.reg j) (by
      change _ ∉ [Component.reg 5,.reg 4,.rip]
      simp at ne ⊢
      exact ⟨ne.2,ne.1⟩) rfl

theorem finish {v : Word} (h : Here s 0x77) (f : Frame origin s)
    (value : (dword s 10).setWidth 64 = v) :
    ∃ t, Path s t 3 ∧ Returned origin t v ∧ t.external = s.external := by
  obtain ⟨u,eu⟩ := finishCode h
  have fu := f.next eu.seg (by decide)
  obtain ⟨w,sw,hw,rsp,bp,keep,mem⟩ := popBP eu.atNext fu
  have top : stackTop w = stackTop origin := by
    change memLoad w.external (stackPtr w) 64 = _
    rw [mem,rsp,fu.ra]
  have text := hw.part [0xc3] rfl
  have pre : DataRetPre (pc 0x7b) w :=
    ⟨⟨hw.ip,by rw [rsp]; exact fu.ret.of_external_eq mem⟩,by rw [top]; exact fu.target⟩
  obtain ⟨t,step,ready,e⟩ := ret_effect_step_data (pc 0x7b) w hw.ready text pre
  have mt : t.external = w.external :=
    ret_effect_exact_data (pc 0x7b) w hw.ready text pre t step
  have leave : ∀ j, j ≠ 4 → gpr t j = gpr w j := fun j ne =>
    e.agrees.agree (.reg j) (by simp; exact ne) rfl
  have bytes : StackUse w 0x7b :=
    ⟨by simp,fun _ => ⟨pre.1.2.low,DataModel.accessible_present pre.1.2.mem⟩,fun _ => pre.2⟩
  refine ⟨t,.cons eu.step (.cons sw (.cons ⟨⟨0x7b,by decide,hw,bytes⟩,step,.inl mt⟩ (.nil _))),
    ⟨ready,e.rip.trans top,?_,?_,(leave 5 (by decide)).trans bp,?_⟩,mt.trans (mem.trans eu.mem)⟩
  · rw [← rsp]; exact e.writes
  · rw [leave 0 (by decide), keep 0 (by decide),eu.val,value]
  intro j hj
  have ne := (show ∀ j ∈ saves, j ∉ ([4,5] : List Reg) by decide) j hj
  exact (leave j (by simp at ne; exact ne.1)).trans ((keep j ne).trans (fu.regs j hj))

end JobChannel.CoreTransfer
