import Harness.Proofs.Controller.AppendBranch
import Harness.Proofs.Controller.AppendEnd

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
variable [DataModel σ]

structure Fragment (s : X86.State σ) (x : Word) (pos n : Nat) (raw : Bytes) : Prop where
  size : raw.length = if x = 0 then 0 else n
  source : ByteSource s x raw
  apart : x = 0 ∨ x.toNat + raw.length ≤ (bump requestAddr pos).toNat ∨
      (bump requestAddr pos).toNat + raw.length ≤ x.toNat ∧ x.toNat+raw.length ≤ 2^64

theorem Fragment.move (h : Fragment s x pos n raw) (eq : t.external = s.external) :
    Fragment t x pos n raw := by
  have same := Binary.Change.still (lo := 0) (hi := 0) eq
  exact ⟨h.size,⟨fun i lt => same.read (h.source.read i lt),by rw [eq]; exact h.source.data⟩,h.apart⟩

theorem reserve (s : X86.State σ) (pos n : Nat) : Fragment s 0 pos n [] :=
  ⟨by simp,⟨fun _ h => (Nat.not_lt_zero _ h).elim,.nil⟩,.inl rfl⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem copiedKeep (h : Steady origin s) (e : Keep s t [0,9,10]) : Steady origin t := by
  intro r free
  have skip : r ∉ ([0,9,10] : List Reg) := by
    simp only [List.mem_cons,not_or] at free ⊢
    exact ⟨free.1,free.2.2.2.2.2⟩
  exact (e r skip).trans (h r free)

variable [Separate σ]

theorem copyOrReserve (file : appendCode.found img) (p : Placed img s 0x47c)
    (m : Measured origin s x pos n) (fit : pos+n ≤ maxRequest)
    (src : Fragment s x pos n raw) (room : Span s (bump requestAddr pos) n) :
    ∃ t, Placed img t 0x4a5 ∧ Compiled.Route appendCode s t ∧ EndAt origin t pos n ∧
      Binary.Change s t (bump requestAddr pos).toNat ((bump requestAddr pos).toNat+raw.length) ∧
      Resident t.external (bump requestAddr pos) raw := by
  have small : n < 2^32 := by unfold maxRequest at fit; omega
  obtain ⟨a,pa,ea⟩ := checkSource (p.site file) m small
  have size := src.size
  by_cases skip : x = 0 ∨ n = 0
  · have none : raw = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [size]
      split <;> first | rfl | exact skip.resolve_left ‹_›
    rw [copyAt,ite_eq_left skip] at pa
    have same := m.same ea
    rw [none]
    exact ⟨a,p.advance pa,pa.encoded,⟨same.keep,same.start,same.arg⟩,.still pa.mem,.nil⟩
  have ne := not_or.mp skip
  rw [copyAt,ite_eq_right skip] at pa
  rw [ite_eq_right ne.1] at size
  subst n
  obtain ⟨b,pb,save,init⟩ :=
    beginCopy file (p.advance pa) (m.same ea) (Nat.pos_of_ne_zero ne.2)
  have eq := (pa.join pb).mem
  obtain ⟨t,path,last,ch,mem⟩ := copy file init fit (src.move eq).source
    (room.move (Binary.Change.still (lo := 0) (hi := 0) eq)) (src.apart.resolve_left ne.1)
  have pt := last.placed
  rw [appendPc,ite_eq_right (Nat.lt_irrefl _)] at pt
  exact ⟨t,pt,(pa.join pb).encoded.join path,⟨copiedKeep save last.keep,last.start,last.arg⟩,
    (Binary.Change.still eq).then ch,mem⟩

end JobChannel.Controller
