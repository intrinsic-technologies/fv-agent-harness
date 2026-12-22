import Harness.Proofs.ProcessService.HighPartsEmpty
import Harness.Proofs.ProcessService.HighLabelSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
open Transport

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v ancestor : X86.State σ} {i j k n pc obj addr stop : Nat} {x : Word}
  {P : Nat → Prop} {mode : Bool} {items : List Item} {f : Fields.Index}
  {tab : Table} {bs xs ys expected : Bytes}

variable [Separate σ] [StackModel σ]

theorem stageText (add : Decode.Checked.HighAdd) (p : Checked s t ancestor 0x4870 obj i true items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit)
    (eq : (tab.row (f.get 17)).string = some ys) :
    if fits items ys then ∃ u, Active s u ancestor 0x4886 obj i true (items ++ [.message ys])
    else Reject s ancestor := by
  have idx := p.args.field p.fields (k := 17) (l := 76) (by decide) (by decide)
  obtain ⟨a,ha,ga⟩ := x4870 (CertCursor.start p.site) (p.read32 76 (by decide))
  rw [p.frame 76,show memLoad _ _ 32 = _ from idx] at ga
  obtain ⟨b,hb,gb⟩ := x4873 ha
  obtain ⟨c,hc,gc⟩ := x4876 hb
  obtain ⟨d,hd,gd⟩ := x487b hc
  rw [BitVec.xor_self] at gd
  have pd := p.toActive.later hd (by rw [gd,gc,gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb,ga]; rfl))
  obtain ⟨e,w,call⟩ := x487d pd.site pd.pushRoom
  have callSite := pd.invoke w (Nat.lt_of_lt_of_le (by decide) p.wide)
  have ptr : gpr d 7 = frameAt ancestor 480 := by rw [gd,gc,gb,ga]; exact p.ptr
  have row := (h.move pd.total pd.away).string _ (bounds 17)
  rw [eq] at row
  have data : StringRow d.external (f.get 17) ys := by cases row; assumption
  have := p.args.above
  have := pd.spNat
  have := p.args.depth
  have := callSite.spNat
  obtain ⟨args,batch⟩ := callSite.addArgs (tag := 7) (id := 0) (xs := []) p.args.parent ptr
    (by omega) pd.batch (by rw [dword,gd,gc]; rfl) (by rw [dword,gd]; rfl)
    (by rw [dword,gd,gc,gb,ga]; exact low32 _) (by simp) data
  have top : stackTop e = pcAt 0x4882 := by
    change memLoad e.external (stackPtr e) 64 = _
    rw [w.sp,w.slot]
  have run := add (callSite.site stageFound) args (by rw [top]; decide)
  unfold fits
  split at run
  · next fit =>
    rw [ite_eq_left fit]
    obtain ⟨r,result,walk⟩ := run
    have back := callSite.back result.result
    have diff : Changed d.external r.external (fun j => nested s j ∨ BatchArea ancestor j) :=
      (callSite.diff.widen (by intro j hj; left; unfold Spills at hj; unfold nested; omega)).trans
        (result.delta.widen (fun j hj => hj.imp (by unfold Spills nested; omega)
          (p.args.parent.addArea result.row)))
    have pr := pd.toAnchor.after back diff (fun _ hj => hj.imp_left (by unfold scratch nested; omega))
      (.cons call walk)
    have active := pd.returning pr back.saved diff
      (fun _ hj => hj.imp_left (by unfold middle nested; omega)) (batch.message args result)
    obtain ⟨v,hv,gv,fv⟩ := x4882 (CertCursor.start active.site)
    obtain ⟨u,hu,gu⟩ := x4884 hv
    rw [fv,dword,back.result] at hu
    have pu := active.later hu (by rw [gu,gv]) (by
      intro r hr
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,gv])
    exact ⟨u,pu⟩
  · next over =>
    rw [ite_eq_right over]
    obtain ⟨r,result,delta,walk⟩ := run
    have back := callSite.back result
    have pr := pd.toAnchor.afterNested back (pd.toAnchor.nest callSite delta (by decide))
      (.cons call walk)
    obtain ⟨v,hv,gv,fv⟩ := x4882 (CertCursor.start pr.site)
    obtain ⟨u,hu,gu⟩ := x4884 hv
    rw [fv,dword,back.result] at hu
    have pu := pr.later hu (by rw [gu,gv]) (by rw [gu,gv])
    exact reject pu

def Reached (s ancestor : X86.State σ) (obj i : Nat) (mode : Bool) : Option (List Item) → Prop
  | none => Reject s ancestor
  | some items => ∃ u, Active s u ancestor 0x4886 obj i mode items

theorem projectText_run (add : Decode.Checked.HighAdd) (p : Checked s t ancestor 0x4831 obj i mode items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit)
    (ok : textValid mode (tab.row (f.get 17)).string = true) :
    Reached s ancestor obj i mode (projectText tab mode f items) := by
  obtain ⟨a,pa⟩ := chooseMode p
  cases mode
  · exact ⟨a,pa.toActive⟩
  · rw [projectText,ite_eq_left (show true = true from rfl)]
    have b := annotations pa h bounds
    split at b
    · next yes =>
      rw [ite_eq_left yes]
      obtain ⟨b,pb⟩ := b
      have c := logprobs pb h bounds
      split at c
      · next valid =>
        rw [ite_eq_left valid]
        obtain ⟨c,pc⟩ := c
        cases eq : (tab.row (f.get 17)).string with
        | none => rw [eq] at ok; contradiction
        | some ys =>
          have run := stageText add pc h bounds eq
          change Reached _ _ _ _ _ (if fits items ys then some (items ++ [.message ys]) else none)
          split at run
          · next fit => rw [ite_eq_left fit]; exact run
          · next full => rw [ite_eq_right full]; exact run
      · next bad => rw [ite_eq_right bad]; exact c
    · next bad => rw [ite_eq_right bad]; exact b

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
