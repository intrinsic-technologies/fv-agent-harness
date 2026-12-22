import Harness.Proofs.RoleAuthority
import Harness.Proofs.RamfsModel
import Harness.Proofs.RamfsPut

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.IrqMemory

open X86 X86.Machine X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Channel _root_.JobChannel.HTTPS.Agent.Low.Direct Ramfs
open Pipes (small_add)

def Agree (m n : Ram) : Prop :=
  ∀ x : Word, Protected x → (x.toNat < 0x1208fd8 ∨ 0x1209000 ≤ x.toNat) → m[x]? = n[x]?

variable {m n u : Ram}

theorem Agree.symm (a : Agree m n) : Agree n m := fun x p o => (a x p o).symm

theorem Agree.low (a : Agree m n) (x : Word) (h : x.toNat < 0x1208fd8) : m[x]? = n[x]? :=
  a x (.inl (by omega)) (.inl h)

theorem Agree.high (a : Agree m n) : High m n := by
  intro x hx
  exact a x (.inr hx) (.inr (by unfold remoteByte at hx; omega))

theorem Agree.load (a : Agree m n) (x : Word) (bits : Nat)
    (h : x.toNat + bits / 8 ≤ 0x1208fd8) : memLoad m x bits = memLoad n x bits := by
  apply Sched.loadEq
  intro j hj
  exact a.low _ (by rw [small_add (by omega)]; omega)

theorem Agree.disk (a : Agree m n) : SameDisk m n :=
  ⟨fun x h => a.low x (by omega), a.high⟩

theorem Agree.fds (a : Agree m n) : SameFds n m := by
  intro s fd
  have hb := fdAddr_bounds s fd
  have hf := fdFlagsAddr_val s fd
  exact ⟨congrArg BitVec.toNat (a.load _ 16 (by omega)), a.load _ 8 (by omega)⟩

theorem Agree.authority (a : Agree m n) : SameAuthority n m := by
  intro s
  have field (off : Nat) (h : off ≤ 712) :
      memLoad m (Roles.procAddr s + BitVec.ofNat 64 off) 32 =
        memLoad n (Roles.procAddr s + BitVec.ofNat 64 off) 32 := by
    have := procOffset s off (by omega)
    exact a.load _ _ (by omega)
  exact ⟨field 704 (by decide), field 708 (by decide), field 712 (by decide)⟩

theorem Agree.global (a : Agree m n) (gc : GlobalConfinement n) : GlobalConfinement m :=
  ⟨a.fds.preserve gc.1, a.authority.preserve gc.2⟩

theorem Agree.fileLink (a : Agree m n) {i : Fin 128} (h : FileLink n i) : FileLink m i := by
  obtain ⟨live,ino,id,blocks⟩ := h
  have hi := ofileAddr_bounds i
  have loc := ofile8_toNat i
  refine ⟨?_,ino,(a.load _ 32 (by omega)).trans id,?_⟩
  · intro x lo top
    rw [a.low x (by omega)]
    exact live x lo top
  · intro j hj
    have := blockNat ino hj
    rw [a.load _ _ (by omega)]
    exact blocks j hj

theorem Agree.filesystem (a : Agree m n) (inv : RamfsInvariants n) (pages : ReadPool n) :
    RamfsInvariants m ∧ ReadPool m ∧ ∀ i, inodeBytes m i = inodeBytes n i :=
  let f := a.disk.filesystem
  ⟨f.inv inv, f.pages pages, f.contents inv pages⟩

theorem Agree.buffer (a : Agree m n) {f : Nat → Word} {len : Nat}
    (loc : ∀ j < len, (f j).toNat < 0x1208fd8 ∨ 2^32 ≤ (f j).toNat) :
    Ramfs.buffer m f len = Ramfs.buffer n f len := by
  apply List.ext_getElem
  · simp [Ramfs.buffer]
  intro j hj _
  simp only [Ramfs.buffer,List.length_ofFn] at hj
  simp only [Ramfs.buffer,List.getElem_ofFn]
  apply congrArg (fun byte : Option UInt8 => byte.getD 0)
  rcases loc j hj with low | high
  · exact a.low _ low
  · exact a.high _ (.inr high)

theorem Agree.kernelBuffer (a : Agree m n) (io : KernelBuffer) {len : Nat}
    (size : len ≤ 8388608) : Ramfs.buffer m io.byte len = Ramfs.buffer n io.byte len := by
  apply a.buffer
  intro j hj
  have := io.high
  left
  unfold KernelBuffer.byte num
  rw [small_add (by omega)]
  omega

theorem Agree.copy {m₁ n₁ : Ram} (src : Agree m n) (dst : Agree m₁ n₁)
    {fromAddr toAddr : Nat → Word} {len : Nat}
    (fromPlace : ∀ j < len, (fromAddr j).toNat < 0x1208fd8 ∨ 2^32 ≤ (fromAddr j).toNat)
    (toPlace : ∀ j < len, (toAddr j).toNat < 0x1208fd8 ∨ 2^32 ≤ (toAddr j).toNat)
    (bytes : ∀ j < len, n₁[toAddr j]? = n[fromAddr j]?) :
    ∀ j < len, m₁[toAddr j]? = m[fromAddr j]? := by
  have atAddr {x : Word} {q u : Ram} (a : Agree q u)
      (place : x.toNat < 0x1208fd8 ∨ 2^32 ≤ x.toNat) : q[x]? = u[x]? :=
    place.elim (a.low x) (fun h => a.high x (.inr h))
  intro j hj
  exact (atAddr dst (toPlace j hj)).trans ((bytes j hj).trans (atAddr src (fromPlace j hj)).symm)

end JobChannel.HTTPS.Agent.Low.IrqMemory
