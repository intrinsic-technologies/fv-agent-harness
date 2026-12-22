import Harness.Proofs.Broker.Context
import Harness.Proofs.Broker.Retirement

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
variable [DataModel σ] [StackModel σ] {root : X86.State σ} {cap i left : Nat}
    {cover live failed drain : Bool} {k : Bool → Bool → Program}

omit [StackModel σ] in
private theorem statusAfter (h : Point root s 0x93) (p : Context s cap i cover failed) :
    let lost := (dword s 0 == 0)
    ∃ t, Point root t (if lost && !cover then 0xcc else 0xa8) ∧
      Context t cap i cover (lost || failed) ∧
      gpr t 1 = 0 ∧ octet t 2 = marker lost ∧ dword t 15 = 1 := by
  dsimp only
  obtain ⟨a,pa,ea⟩ := run93 h
  obtain ⟨b,pb,eb,z⟩ := run95 pa
  obtain ⟨c,pc',ec,fc⟩ := run97 pb
  obtain ⟨d,pd,ed,fd⟩ := run9a pc'
  obtain ⟨e,pe,ee⟩ := runa0 pd
  obtain ⟨f,pf,ef,branch⟩ := runa4 pe
  obtain ⟨t,pt,et⟩ := runa6 pf
  have result : dword a 0 = dword s 0 := by rw [dword,dword,ea]; rfl
  rw [result] at z
  rw [CoreTransfer.cond,condHolds_4,z] at ec
  have status : dword d 12 = bit failed := by
    simpa [dword,setReg,ed,ec,eb,ea] using p.flag
  have one : dword d 15 = 1 := by rw [dword,ed]; rfl
  rw [CoreTransfer.cond,condHolds_4,fd,fc,z,status,one] at ee
  have caller : dword e 0 = dword s 0 := by rw [dword,dword,ee,ed,ec,eb,ea]; rfl
  have mode : dword e 3 = bit cover := by
    simpa [dword,setReg,ee,ed,ec,eb,ea] using p.mode
  have go : cond f 4 = ((dword s 0 == 0) && !cover) := by
    rw [CoreTransfer.cond,condHolds_4,branch,caller,mode]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Bool.and_eq_true]
    cases cover <;> simp [bit]
  rw [go] at pt
  refine ⟨t,pt,⟨p.limit,p.turn,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simpa [dword,setReg,et,ef,ee,ed,ec,eb,ea] using p.count
  · simpa [dword,setReg,et,ef,ee,ed,ec,eb,ea] using p.index
  · simpa [dword,setReg,et,ef] using mode
  · rw [dword,et,ef,ee]
    cases dword s 0 == 0 <;> cases failed <;> rfl
  · rw [et,ef,ee,ed,ec,eb,ea]
    change (dword s 1 ^^^ dword s 1).setWidth 64 = 0
    simp
  · rw [octet,et,ef,ee,ed,ec]
    exact narrow _ _
  · rw [dword,et,ef,ee,ed]; rfl

theorem after_delivery (h : Point root s 0x93) (p : Context s cap i cover failed)
    (later : Continue σ cap i cover k) :
    Matches root (delivered cover failed k (dword s 0)) := by
  obtain ⟨v,pv,ctx,z,mode,one⟩ := statusAfter h p
  by_cases stop : (dword s 0 == 0) && !cover
  · obtain ⟨zero,off⟩ := Bool.and_eq_true_iff.mp stop
    rw [ite_eq_left stop] at pv
    have absent : cover = false := by simpa using off
    rw [delivered,ite_eq_left (beq_iff_eq.mp zero),absent]
    exact finish pv one
  rw [ite_eq_right stop] at pv
  obtain ⟨w,pw,ew⟩ := runa8 pv
  obtain ⟨t,pt,et⟩ := runaa pw
  rw [mode,z] at ew
  have nxt : Context t cap i cover ((dword s 0 == 0) || failed) := by
    apply ctx.same
    intro r member
    have ne : r ≠ 1 := fun eq => by subst r; revert member; decide
    rw [et,ew,setReg,ite_eq_right ne]
  have flag : dword t 1 = bit (dword s 0 == 0) := by
    rw [dword,et,ew]
    cases dword s 0 == 0 <;> rfl
  have res := later pt nxt flag
  unfold delivered
  split
  · next zero =>
      rw [zero,beq_self_eq_true] at stop res
      cases cover
      · contradiction
      · exact res
  · next nz =>
      rw [beq_eq_false_iff_ne.mpr nz] at res
      exact res

end JobChannel.Broker.Linked
