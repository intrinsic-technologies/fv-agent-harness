import Harness.Proofs.ServiceHistoryTraversal

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {items : List Item}

omit [Bindings] in
theorem emptyTest (small : items.length ≤ 8) :
    (BitVec.ofNat 8 items.length == 0) = decide (items = []) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,decide_eq_true_eq,← List.length_eq_zero_iff]
  change _ = 0 ↔ _
  omega

variable [StackModel σ] [Separate σ]

theorem projection (h : Guarded .send code s t 0x2412) (args : Entry .send s state bs)
    (fit : fits requestMax bs.length) (base : gpr t 12 = Routine.send.input)
    (count : gpr t 14 = word bs.length) (old : Fields t.external state) :
    (eat bs state.projection = none ∧ Returns .send s (close state)) ∨
    ∃ u xs, eat bs state.projection = some xs ∧ Flow s t u 0x243c ∧
      gpr u 12 = Routine.send.input ∧ gpr u 13 = word state.projection.length := by
  have small := old.proj.small
  obtain ⟨a,pa,ga⟩ := at2412 h.toSite.start (h.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨b,pb,gb,fb⟩ := at2419 pa
  obtain ⟨c,pc,gc⟩ := at241c pb
  have n : gpr a 13 = word state.projection.length := by
    rw [ga,old.proj.count,widen32 (by omega)]; rfl
  have len : dword a 14 = word32 bs.length := by
    rw [dword,ga]; change (gpr t 14).setWidth 32 = _; rw [count,shrink]
  rw [fb,len,dword,n,shrink,natWord32 args.size,natWord32 (by omega)] at pc
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  by_cases lt : bs.length < state.projection.length
  · simp only [lt,decide_true,ite_true] at hc
    exact .inl ⟨short lt,reject hc.toGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hc
  obtain ⟨d,pd,gd⟩ := at2422 hc.toSite.start
  obtain ⟨e,pe,ge⟩ := at2429 pd
  obtain ⟨f,pf,gf⟩ := at242c pe
  have hf := hc.step pf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
    (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  have inputPtr : gpr f 7 = Routine.send.input := by rw [gf,ge,gd,gc,gb,ga]; exact base
  have prior : Static f.external (gpr f 6) state.projection := by
    have loc : gpr f 6 = projectPtr := by rw [gf,ge,gd]; rfl
    rw [loc]
    exact ⟨(hf.fields old).proj.buffer,by change 0x1001666a0 + _ ≤ _; omega⟩
  obtain ⟨g,_,call,ok⟩ := compare hf.toGuarded (at242f hf.toSite) (xs := bs)
    (by rw [inputPtr]; exact input hf.toWork args fit) prior (Nat.le_of_not_gt lt)
    (by rw [gf,ge,gd,gc,gb]; exact n)
  have hg := hf.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at2434 hg.toSite.start
  obtain ⟨u,pu,gu⟩ := at2436 pj
  rw [fj,ok] at pu
  have hu := hg.sameRegs pu (gu.trans gj)
  by_cases eq : bs.take state.projection.length = state.projection
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_⟩
  · rw [gu,gj,call.saved 12 (by decide),gf,ge,gd,gc,gb,ga]; exact base
  rw [gu,gj,call.saved 13 (by decide),gf,ge,gd,gc,gb]; exact n

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission
