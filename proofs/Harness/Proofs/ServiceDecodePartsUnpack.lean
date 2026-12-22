import Harness.Proofs.ServiceDecodePartsActive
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

def presence : Option Fields.Index → BitVec 32
  | none => 0
  | some f => f.bits

theorem Invoke.unpack [Separate σ] [StackModel σ] {tab : Table}
    (w : Invoke t u 0x43fb j) (tabAt : Contains t.external tab) (pos : 0 < i) (lt : i < tab.limit)
    (arg : dword t 7 = BitVec.ofNat 32 i)
    (dst : gpr t 6 = x) (above : (stackPtr t).toNat ≤ x.toNat)
    (top : x.toNat + 80 ≤ 0x103ff0000) :
    ∃ v, After t v j ((presence (tab.fields i)).setWidth 64) ∧
      Changed t.external v.external (fun l => Spills t 14 l ∨ SpanAt x 80 l) ∧
      ∀ f, tab.fields i = some f → Fields.Grid v.external x f := by
  have := w.spNat
  have := w.depth
  have dst' : gpr u 6 = x := (w.keep 6 (by decide)).trans dst
  have args : Fields.Args u := ⟨w.args,w.constants,w.depth,
    by rw [dst']; omega,by rw [dst']; exact top⟩
  have doc := tabAt.move w.diff (by unfold TableAway Spills; intros; omega)
  obtain ⟨v,r⟩ := Fields.unpack_run (w.site unpackFound) args
    (by rw [dword,w.keep 7 (by decide)]; exact arg) (doc.object pos lt)
  have res : Fields.Result u v (tab.fields i) := r
  have done : Fields.Returned u v (presence (tab.fields i)) ∧
      ∀ f, tab.fields i = some f → Fields.Grid v.external x f := by
    cases eq : tab.fields i with
    | none =>
      rw [eq] at res
      exact ⟨res,by intro f bad; contradiction⟩
    | some f =>
      rw [eq] at res
      rw [Fields.Result] at res
      refine ⟨res.1,?_⟩
      intro g e; cases e; rw [← dst']; exact res.2
  refine ⟨v,w.back done.1.result,?_,done.2⟩
  refine (w.diff.widen (by intro l h; left; unfold Spills at *; omega)).trans
    (done.1.delta.widen ?_)
  unfold Fields.writes
  rw [dst']
  intro l h
  exact h.imp_left (by unfold Spills; omega)

namespace Parts
variable {mode : Bool} {obj : Nat} {tab : Table}
variable [Separate σ] [StackModel σ]

theorem unpackPart (p : Active s t ancestor 0x47cb obj i mode items)
    (h : Contains s.external tab) (pos : 0 < i) (lt : i < tab.limit) :
    ∃ u, Active s u ancestor 0x47da obj i mode items ∧ dword u 0 = presence (tab.fields i) ∧
      ∀ f, tab.fields i = some f → Fields.Grid u.external (fieldsAt s) f := by
  obtain ⟨a,ha,ga⟩ := x47cb p.site.start
  rw [p.index] at ga
  obtain ⟨b,hb,gb⟩ := x47ce ha
  have pb := p.later hb (by rw [gb,ga]; rfl) (by
    intro r hr
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [gb,ga]; rfl))
  obtain ⟨c,w⟩ := x47d5 pb.site pb.pushRoom
  have callSite := pb.invoke w (Nat.lt_of_lt_of_le (by decide) p.wide)
  have dst : gpr b 6 = fieldsAt s := by
    rw [gb,ga]; exact p.frame 144
  have := p.args.grid
  have := pb.spNat
  have := p.args.depth
  obtain ⟨u,r,du,fields⟩ := callSite.unpack (h.move pb.total pb.away) pos lt
    (by rw [dword,gb,ga]; exact low32 _) dst (by omega) p.args.grid.2
  have bound : ∀ l, (Spills b 14 l ∨ SpanAt (fieldsAt s) 80 l) → middle s l :=
    by unfold Spills SpanAt middle; intros; omega
  have pu := pb.toAt.after r du (by
    intro l hl; have := bound l hl; left; unfold middle at this; unfold scratch; omega)
  exact ⟨u,pb.resume pu r.saved du bound,by rw [dword,r.result,low32],fields⟩

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
