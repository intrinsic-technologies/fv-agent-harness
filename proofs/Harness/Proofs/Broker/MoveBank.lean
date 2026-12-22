import Harness.Proofs.Broker.MoveState
import Harness.Proofs.Broker.HeaderCall

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary.Mover

open _root_.JobChannel.Harness
variable [DataModel σ] {origin a b : X86.State σ} {i j k n : Nat} {x v : Word}
  {img : ByteArray} {vs : List Word} {d left raw : Bytes} {signals : List Signal}
variable {q : Args} {xs : List Attempt} {z : End σ} {fd : Word32}

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

def Edits (s t : X86.State σ) (js : List Reg) := Keep s t js

variable {js ks : List Reg}

theorem Edits.start (s : X86.State σ) (js : List Reg) : Edits s s js := fun _ _ => rfl

theorem Edits.same (h : Edits a s js) (e : gpr t = gpr s) : Edits a t js :=
  fun j q => by rw [e]; exact h j q

theorem Edits.write (h : Edits a s js) {r : Reg} (e : gpr t = setReg (gpr s) r v)
    (free : r ∈ js := by decide) : Edits a t js := by
  intro j ok
  have ne : j ≠ r := fun eq => ok (eq.symm ▸ free)
  rw [e]; simp only [setReg,ne,↓reduceIte]
  exact h _ ok

theorem Edits.grow (h : Edits s t js) (le : js ⊆ ks) : Edits s t ks :=
  fun j no => h j (fun ok => no (le ok))

theorem Index.retain (idx : Index q s i) (e : Edits s t js)
    (clean : js ⊆ ([0,1,2,6,11] : List Reg) := by decide) : Index q t i := by
  have saved : Keep s t [0,1,2,6,11] := e.grow clean
  exact ⟨(saved 3 (by decide)).trans idx.base,(saved.dword 5 (by decide)).trans idx.cap,
    (saved 7 (by decide)).trans idx.port,(saved.dword 8 (by decide)).trans idx.good,
    (saved.dword 9 (by decide)).trans idx.dir,(saved.dword 10 (by decide)).trans idx.total,
    (saved.dword 14 (by decide)).trans idx.offset⟩

end

def workRegs : List Reg := [0,1,2,3,5,6,7,8,9,10,11,14]

theorem Saved.forward (h : Saved img origin s i) (path : March s t j)
    {js : List Reg} (e : Edits s t js) (le : js ⊆ workRegs := by decide) :
    Saved img origin t j := by
  have clean := e.grow le
  have sp : stackPtr t = stackPtr s := clean 4 (by decide)
  have enlarged := clean.grow
    (show workRegs ⊆ ([0,1,2,3,4,5,6,7,8,9,10,11,14] : List Reg) by decide)
  exact ⟨h.pos.readOnly path.toCursor sp,by rw [sp,h.stack],by rw [sp,h.distance],
    fun r ok => (enlarged r ok).trans (h.rest r ok)⟩

theorem Supply.start (e : Input img q origin) (ch : Change origin s floor (stackPtr origin).toNat) :
    Supply origin s q [] q.data := by
  refine ⟨rfl,?_,s,ch,Change.still rfl⟩
  split
  · next w =>
    rcases e.safe with low|high
    · exact ch.resident (e.resident w) low (by decide)
    · exact ch.higher (e.resident w) (by omega) e.fit
  · exact .nil

end Binary.Mover

end JobChannel.Broker.Linked
