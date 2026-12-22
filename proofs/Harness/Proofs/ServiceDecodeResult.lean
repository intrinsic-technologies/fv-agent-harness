import Harness.Proofs.Controller.Owner
import Harness.Proofs.ServiceDecodeStart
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

structure Constants (m : σ) : Prop where
  imageBytes : ∀ i, 0x27000 ≤ i → i < 0x2d498 →
    PhysicalMemory.read m (pcAt i) = some (atOffset (0x1000+i))
  readable : ∀ s : X86.State σ, s.external = m → ∀ x n, 0x100027000 ≤ x.toNat →
    x.toNat + n ≤ 0x10002d498 → DataReadable s x n

def ResponseData (m : σ) (raw bs : Bytes) : Prop :=
  bs ≠ [] → ∃ answer a stop chunks,
    decode (Controller.owner .primeCounting).model raw = some answer ∧ bs = answer.body ∧
    Pieces chunks answer.output ∧ Retained m raw a stop chunks

theorem ResponseData.history (p : ResponseData s.external raw bs) (ok : bs ≠ [])
    (h : Binary.Site historyCode s 0x3fbe) (args : HistoryArgs s)
    (input : Resident s.external (gpr s 7) buf) (len : buf.length = (dword s 6).toNat)
    [Separate σ] [StackModel σ] :
    ∃ t frag, HistoryDone s t frag ∧ History.Decoded (Controller.owner .primeCounting).model raw (bs,frag) := by
  obtain ⟨answer,a,stop,chunks,decoded,body,objects,data⟩ := p ok
  obtain ⟨t,done⟩ := direct_history h args data input len
  subst bs
  exact ⟨t,_,done,decodedHistory decoded objects _⟩

omit [Bindings] in
theorem constantAddr (hi : i < 0x2d498) : (pcAt i).toNat = 0x100000000+i :=
  bump_nat entry i (by change 0x100000000 + _ < _; omega)

theorem Constants.move (l : Constants m) (d : Changed m m' P)
    (off : ∀ j, 0x100027000 ≤ j → j < 0x10002d498 → ¬ P j) : Constants m' := by
  constructor
  · intro n lo hi
    have := constantAddr hi
    rw [d.keep _ (off _ (by omega) (by omega)),l.imageBytes n lo hi]
  · intro a eq x n lo hi
    have r := l.readable {a with external := m} rfl x n lo hi
    exact ⟨r.low,by rw [eq]; exact d.rights r.mem⟩

theorem Constants.data (l : Constants m) (pin : RoSlice n bs) : Resident m (pcAt n) bs := by
  obtain ⟨lo,hi,bytes⟩ := pin
  intro i lt
  have eq := l.imageBytes (n+i) (by omega) (by omega)
  rw [bytes ⟨i,lt⟩,pcAt,BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact eq

theorem Constants.string (l : Constants t.external) (pin : RoSlice n (bs ++ [0]))
    (clean : 0 ∉ bs) : ToolsArgs.CStringAt t (pcAt n) bs := by
  refine ⟨⟨?_,l.data pin⟩,clean⟩
  intro i lt
  obtain ⟨lo,hi,_⟩ := pin
  have eq : bump (pcAt n) i = pcAt (n+i) := by
    rw [bump,pcAt,pcAt,BitVec.ofNat_add,BitVec.add_assoc]
  rw [eq]
  have := constantAddr (i := n+i) (by omega)
  exact l.readable t rfl _ _ (by omega) (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
