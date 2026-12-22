import Harness.Proofs.ProcessFileBytesScalar
import Kernel.Proofs.ProcessFilesHandlers
import Harness.Proofs.ProcessPinned

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessFileBytes Kernel.Proofs.Direct.ProcessFiles
open Harness.Spec.Headline.ToolIO JobChannel.HTTPS.Agent
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {r : KernelRun} {i j t pos : Nat} {p : Slot} {u : Files.Inode}

private theorem stable_survives (h : Stable r.state i j u pos) :
    Survives r i j u pos := by
  intro l lo hi
  obtain ⟨same,live,value⟩ := h l lo hi
  exact ⟨congrArg BitVec.toNat same,live,value⟩

private theorem written_hit (pin : Kernel.Proofs.Direct.pin = Harness.Spec.Runtime.large)
    {c : UInt8} (h : Written r i t p u pos c) : ∃ o, Hit r.state i t p o u pos := by
  obtain ⟨entry,number,applied,positive,o,file,range⟩ := h
  refine ⟨o,?_,number,applied,positive,file,?_⟩
  · rw [pin]
    exact entry
  rcases range with ⟨lo,hi,_⟩ | ⟨lo,hi,_⟩
  · exact .inl ⟨lo,hi⟩
  · exact .inr ⟨lo,hi⟩

theorem byteHistoryAtCuts (frames : FramesAtCuts) (scalar : ∀ w e sig b, EffectFor w e sig b 1)
    (vector : VectorBytesAtCuts) : ByteHistoryAtCuts := by
  have pin : Kernel.Proofs.Direct.pin = Harness.Spec.Runtime.large := Kernel.Proofs.Direct.pin_eq_pinned
  intro r k n _ cov i j _ order bound user later kernel u pos present
  have boot : Booted Kernel.Proofs.Direct.pin r.world r.env r.initial := by
    rw [pin]
    exact r.boot
  have visit : Visit r.state i j :=
    frames (sig := r.signals) (i := i) boot (cov.mono bound) order user later kernel
  rcases visit u pos present with ⟨kept,away⟩ | ⟨t,p,o,lt,hit,same,kept⟩
  · refine .inl ⟨stable_survives kept,?_⟩
    intro t p c le written
    obtain ⟨o,h⟩ := written_hit pin written
    exact away t p o le h
  refine .inr ⟨t,p,lt,?_,congrArg BitVec.toNat same,stable_survives kept⟩
  obtain ⟨_,live,value⟩ := kept t (Nat.le_refl _) (Nat.le_of_lt lt)
  change Written r i t p u pos (Files.byte (r.state j).cpu.external u pos)
  rw [← value]
  have covered := cov.mono (Nat.le_trans (Nat.le_of_lt lt) bound)
  have kind := hit.number
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with one | three
  · have num : Files.Number (r.state i) p :=
      .inr ⟨by change nr r.state i ∈ _; rw [one]; decide,o,u,hit.file⟩
    exact scalar_written pin hit one
      (scalar _ _ _ _ boot covered hit.entry one num hit.applied) live
  exact vector r covered three hit live

end Harness.Proofs.ProcessToolFiles
