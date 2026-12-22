import Harness.Proofs.ServiceDecodeDocAttach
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
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc
variable {book book' : Archive} {fs : List Parent} {f : Parent} {key : Bytes}
  {r : Kid} {again : Resume} {o : Atom.Output}

theorem PostedChild.comma (p : PostedChild s t raw book i (f::fs) r xs)
    (eq : ws xs = 44::tail) (pu : Begin s u raw.length (i+1) (skip r.stop xs+1)
      (fs.length+1) tail)
    (diff : Changed t.external u.external (fun k => Close.Restart s k ∨ Moved s k)) :
    Pending s raw u.external book (i+1) (skip r.stop xs+1)
      ({f with kids := f.kids ++ [r]}::fs) := by
  let j := skip r.stop xs+1
  have more : r.stop < j := by have := ws_len xs; unfold j skip; omega
  have h := p.attach more
  have hi : r.next ≤ 65536 := p.next.symm ▸ pu.high
  have fit : j ≤ 4194304 := Nat.le_trans (Nat.le_add_right ..) pu.cursor.fit
  have depth := pu.more
  have lt := h.shell.lt
  have first := h.prior.le
  have last := p.lt
  have step := p.step
  have keep := Keep.comma pu.args (i := r.next) (by omega) fit (fs.length+1)
  have safe : Keep s r.index r.start (fs.length+1)
      (fun k => Close.Restart s k ∨ Moved s k) :=
    ⟨fun k mem => keep.off k (by unfold Protected at mem ⊢; omega),keep.slots⟩
  have off : ∀ k, Protected (f.index+1) r.next j k →
      ¬ (Close.Restart s k ∨ Moved s k) :=
    fun k mem => keep.off k (by unfold Protected at mem ⊢; omega)
  have shell := h.shell.move (book' := book) pu.args (by omega) (by omega)
    (by omega) first diff safe (Nat.le_refl _) (fun _ _ => rfl)
  have family := h.prior.more (child := r) h.shell.kind p.leaf last p.pos eq
  rw [Pending,← p.next]
  refine ⟨⟨shell.low,by change f.index < r.next; omega,shell.kind,shell.data,shell.top,?_,?_⟩,
    family,h.up.move pu.args (by omega) (by omega) (by omega) diff
      (safe.shrink lt first (by omega)) (fun _ _ => rfl)⟩
  · exact h.kids.move (by omega) fit diff off (Nat.le_refl _) (fun _ _ _ => rfl)
  · exact h.forest.move (by omega) fit diff off (Nat.le_refl _) (fun _ _ _ => rfl)

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
