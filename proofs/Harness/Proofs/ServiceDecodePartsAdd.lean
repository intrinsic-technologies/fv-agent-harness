import Harness.Proofs.ServiceDecodeInvokeAdd
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Parts
variable {mode : Bool} {obj addr : Nat} {f : Fields.Index} {expected : Bytes}
variable {tab : Table}

def fits (items : List Item) (ys : Bytes) :=
  items.length < 8 ∧ (serialize items).length + added 0 [] ys ≤ 1048576

instance (items : List Item) (ys : Bytes) : Decidable (fits items ys) := by
  unfold fits; infer_instance

variable [Separate σ] [StackModel σ]

theorem stageText (p : Checked s t ancestor 0x4870 obj i true items f)
    (h : Contains s.external tab) (bounds : Fields.Below f tab.limit)
    (eq : (tab.row (f.get 17)).string = some ys) :
    if fits items ys then ∃ u, Active s u ancestor 0x4886 obj i true (items ++ [.message ys])
    else Reject s ancestor := by
  have idx := p.args.field p.fields (k := 17) (l := 76) (by decide) (by decide)
  obtain ⟨a,ha,ga⟩ := x4870 p.site.start (p.read32 76 (by decide))
  rw [p.frame 76,show memLoad _ _ 32 = _ from idx] at ga
  obtain ⟨b,hb,gb⟩ := x4873 ha
  obtain ⟨c,hc,gc⟩ := x4876 hb
  obtain ⟨d,hd,gd⟩ := x487b hc
  rw [BitVec.xor_self] at gd
  have pd := p.toActive.later hd (by rw [gd,gc,gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gd,gc,gb,ga]; rfl))
  obtain ⟨e,w⟩ := x487d pd.site pd.pushRoom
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
  have run := add_run (callSite.site stageFound) args
  unfold fits
  split at run
  · next fit =>
    rw [ite_eq_left fit]
    obtain ⟨r,result⟩ := run
    have back := callSite.back result.result
    have diff : Changed d.external r.external (fun j => nested s j ∨ BatchArea ancestor j) :=
      (callSite.diff.widen (by intro j hj; left; unfold Spills at hj; unfold nested; omega)).trans
        (result.delta.widen (fun j hj => hj.imp (by unfold Spills nested; omega)
          (p.args.parent.addArea result.row)))
    have pr := pd.toAt.after back diff (fun _ hj => hj.imp_left (by unfold scratch nested; omega))
    have active := pd.returning pr back.saved diff
      (fun _ hj => hj.imp_left (by unfold middle nested; omega)) (batch.message args result)
    obtain ⟨v,hv,gv,fv⟩ := x4882 active.site.start
    obtain ⟨u,hu,gu⟩ := x4884 hv
    rw [fv,dword,back.result] at hu
    have pu := active.later hu (by rw [gu,gv]) (by
      intro r hr
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gu,gv])
    exact ⟨u,pu⟩
  · next over =>
    rw [ite_eq_right over]
    obtain ⟨r,result,delta⟩ := run
    have back := callSite.back result
    have pr := pd.toAt.afterNested back (pd.toAt.nest callSite delta (by decide))
    obtain ⟨v,hv,gv,fv⟩ := x4882 pr.site.start
    obtain ⟨u,hu,gu⟩ := x4884 hv
    rw [fv,dword,back.result] at hu
    have pu := pr.later hu (by rw [gu,gv]) (by rw [gu,gv])
    exact reject pu

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
