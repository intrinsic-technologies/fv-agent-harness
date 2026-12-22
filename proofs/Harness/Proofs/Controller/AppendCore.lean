import Harness.Proofs.Controller.AppendResult

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] [Separate σ]

theorem appendBody (file : appendCode.found img) (p : Placed img s 0x461)
    (args : Arguments s x d.length n)
    (src : d.length+n ≤ maxRequest → Fragment s x d.length n raw)
    (earlier : Resident s.external requestAddr d)
    (write : DataWritable s usedAddr 4) (space : Span s requestAddr maxRequest) :
    ∃ t, Placed img t 0x4b2 ∧ Compiled.Route appendCode s t ∧ Steady s t ∧
      Modified s t d.length n ∧ Assembled t d raw n := by
  obtain ⟨a,pa,h⟩ := measure (p.site file) args
  by_cases fit : d.length+n ≤ maxRequest
  · rw [tested,ite_eq_left fit] at pa
    have ch := Binary.Change.still (lo := usedAddr.toNat)
      (hi := requestAddr.toNat+maxRequest) pa.mem
    obtain ⟨t,pt,path,save,modif,result⟩ := appendFit file (p.advance pa) h fit
      ((src fit).move pa.mem) (by rw [pa.mem]; exact earlier) (ch.write write) (space.move ch)
    exact ⟨t,pt,pa.encoded.join path,save,⟨ch.then modif.delta,fun fail =>
      (Nat.not_lt_of_ge fit fail).elim⟩,result⟩
  · rw [tested,ite_eq_right fit] at pa
    refine ⟨a,p.advance pa,pa.encoded,h.keep,⟨.still pa.mem,fun _ => pa.mem⟩,?_,?_,?_⟩
    · rw [pa.mem,total,ite_eq_right fit]; exact args.used
    · rw [pa.mem,after,ite_eq_right fit]; exact earlier
    · rw [success,ite_eq_right fit,h.result]

end JobChannel.Controller
