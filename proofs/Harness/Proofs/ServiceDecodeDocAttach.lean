import Harness.Proofs.ServiceDecodeDocPlan
import Harness.Proofs.ServiceDecodeStackMove
import Harness.Proofs.ServiceDecodeKeep
import Harness.Proofs.ServiceDecodeFamilyEnd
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

omit [Bindings] in
theorem Position.punct (p : Position raw j xs) (eq : ws xs = b::tail)
    (lo : b ≠ 0) (lt : b.toNat < 128) : Position raw (skip j xs+1) tail := by
  obtain ⟨pad,cut,_,valid⟩ := Atom.padSplit p.valid
  rw [eq] at cut valid
  have len := congrArg List.length cut
  rw [List.length_append,List.length_cons] at len
  have ending := ((History.textSplit (xs := []) (ys := tail) lo lt).mp valid).2
  have result := p.advance (bs := pad ++ [b]) (tail := tail) (by
    rw [List.append_assoc]; exact cut) ending
  rw [List.length_append,List.length_singleton] at result
  rwa [show skip j xs+1 = j+(pad.length+1) by unfold skip; rw [eq,List.length_cons]; omega]

structure Attached (s : X86.State σ) (m : σ) (raw : Bytes) (book : Archive)
    (f : Parent) (fs : List Parent) (r : Kid) (j : Nat) : Prop where
  shell : Shell s raw m book r.index r.start fs.length f
  prior : Before raw f.kind f.start f.kids r.key r.start (64-(fs.length+1))
  up : Waiting s raw m book f.index f.start f.key fs
  kids : Kids m book f.kind (f.index+1) r.next j (f.kids ++ [r])
  forest : Forest m raw book (f.index+1) r.next j

theorem PostedChild.attach (p : PostedChild s t raw book i (f::fs) r xs)
    (more : r.stop < j) : Attached s t.external raw book f fs r j := by
  have wait := p.wait
  rw [Waiting] at wait
  obtain ⟨h,prior,name,up⟩ := wait
  have lt := p.lt
  have := p.closed.cursor.fit
  have := p.closed.high
  have := p.step
  have := p.next
  refine ⟨h,prior,up,h.kids.add (r := r) h.lt p.step (Nat.le_refl _) more (by omega)
    ?_ p.link p.row,?_⟩
  · intro obj
    obtain ⟨a,le,cellAt,val⟩ := (name obj).row
    exact ⟨a,by omega,cellAt,val⟩
  · exact (h.forest.move (by omega) (by omega) (Changed.refl (P := fun _ => False)) (by simp)
      (by omega) (fun _ _ _ => rfl)).join
      (p.forest.move (by omega) (by omega) (Changed.refl (P := fun _ => False)) (by simp)
      (by omega) (fun _ _ _ => rfl))

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
