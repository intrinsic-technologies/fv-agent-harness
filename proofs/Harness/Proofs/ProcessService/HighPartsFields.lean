import Harness.Proofs.ProcessService.HighPartsFrame
import Harness.Proofs.ProcessService.HighUnpackInvoke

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

theorem unpackPart (high : HighUnpack) (p : Active s t ancestor 0x47cb obj i mode items)
    (h : Contains s.external tab) (pos : 0 < i) (lt : i < tab.limit) :
    ∃ u, Active s u ancestor 0x47da obj i mode items ∧ dword u 0 = presence (tab.fields i) ∧
      ∀ f, tab.fields i = some f → Fields.Grid u.external (fieldsAt s) f := by
  obtain ⟨a,ha,ga⟩ := x47cb (CertCursor.start p.site)
  rw [p.index] at ga
  obtain ⟨b,hb,gb⟩ := x47ce ha
  have pb := p.later hb (by rw [gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb,ga]; rfl))
  obtain ⟨c,w,call⟩ := x47d5 pb.site pb.pushRoom
  have callSite := pb.invoke w (Nat.lt_of_lt_of_le (by decide) p.wide)
  have dst : gpr b 6 = fieldsAt s := by
    rw [gb,ga]; exact p.frame 144
  have := p.args.grid
  have := pb.spNat
  have := p.args.depth
  obtain ⟨u,r,du,fields,walk⟩ := callSite.certUnpack high call (h.move pb.total pb.away) pos lt
    (by rw [dword,gb,ga]; exact low32 _) dst (by omega) p.args.grid.2
  have bound : ∀ l, (Spills b 14 l ∨ SpanAt (fieldsAt s) 80 l) → middle s l :=
    by unfold Spills SpanAt middle; intros; omega
  have pu := pb.toAnchor.after r du (by
    intro l hl; have := bound l hl; left; unfold middle at this; unfold scratch; omega) walk
  exact ⟨u,pb.resume pu r.saved du bound,by rw [dword,r.result,low32],fields⟩

theorem maskTest (p : Active s t ancestor 0x47da obj i mode items)
    (eq : dword t 0 = f.bits) (grid : Fields.Grid t.external (fieldsAt s) f) :
    if allowed mode f then ∃ u, Checked s u ancestor 0x47eb obj i mode items f
    else Reject s ancestor := by
  obtain ⟨a,ha,ga,fa⟩ := x47da (CertCursor.start p.site)
  obtain ⟨b,hb,gb⟩ := x47dc ha
  rw [fa,eq] at hb
  have pb := p.later hb (by rw [gb,ga]) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [gb,ga])
  by_cases z : f.bits = 0
  · rw [z,beq_self_eq_true] at pb
    rw [ite_eq_right (fun h => h.1 z)]
    exact reject pb.toAnchor
  rw [beq_eq_false_iff_ne.mpr z] at pb
  obtain ⟨c,hc,gc,fc⟩ := x47e2 (CertCursor.start pb.site) (pb.read32 44 (by decide))
  obtain ⟨u,hu,gu⟩ := x47e5 hc
  have val : dword b 0 = f.bits := by rw [dword,gb,ga]; exact eq
  rw [fc,val,pb.frame 44,pb.masks] at hu
  have pu := pb.later hu (by rw [gu,gc]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gu,gc]; rfl))
  split
  · next ok =>
    rw [beq_iff_eq.mpr ok.2] at pu
    refine ⟨u,pu,?_⟩
    rw [hu.mem,hb.mem]; exact grid
  · next bad =>
    rw [beq_eq_false_iff_ne.mpr (fun e => bad ⟨z,e⟩)] at pu
    exact reject pu.toAnchor

theorem checkFields (high : HighUnpack) (p : Active s t ancestor 0x47cb obj i mode items)
    (h : Contains s.external tab) (pos : 0 < i) (lt : i < tab.limit) :
    match tab.fields i with
    | none => Reject s ancestor
    | some f => if allowed mode f then ∃ u, Checked s u ancestor 0x47eb obj i mode items f
      else Reject s ancestor := by
  obtain ⟨a,pa,eq,grid⟩ := unpackPart high p h pos lt
  cases table : tab.fields i with
  | some f =>
    rw [table,presence] at eq
    exact maskTest pa eq (grid f table)
  | none =>
    rw [table,presence] at eq
    obtain ⟨b,hb,gb,fb⟩ := x47da (CertCursor.start pa.site)
    obtain ⟨c,hc,gc⟩ := x47dc hb
    rw [fb,eq,beq_self_eq_true] at hc
    have pc := pa.toAnchor.later hc (by rw [gc,gb]) (by rw [gc,gb])
    exact reject pc

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts.Certified
