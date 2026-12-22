import Kernel.Proofs.LoaderSpan
import Kernel.Proofs.LoaderSpanScrub

namespace Kernel.Proofs.Direct.PrepMemory

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r orig : Ram}
variable {a : Addr} {i : Nat} {bytes : ByteArray}

def source (l : Loader) (i : Nat) : Addr := l.sources[i]?.getD 0

theorem source_eq (x : Module l w m i a bytes) : source l i = a := by
  rw [source,x.source]; rfl

theorem bytes_put (m : Ram) (a : Addr) (b : ByteArray) :
    ramWriteBytes m a b = put m a.toNat b.size (baByte b) := by
  have agree (n : Nat) (le : n ≤ b.size) :
      put m a.toNat n (fun i => b.get! i) = put m a.toNat n (baByte b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn : n < b.size := le
      rw [put_succ,put_succ,ih (by omega),baByte,dite_eq_left hn]
      simp [ByteArray.get!,hn]
      rfl
  exact (writeBytes_eq m a b).trans (agree _ (Nat.le_refl _))

def keyPad (n : Nat) := (4096 - n % 4096) % 4096

def copyKey (m : Ram) (a : Addr) (n : Nat) : Ram :=
  let r := ramWriteBytes m 0x100000000 (ramReadBytes m a n)
  ramWriteZeros r (BitVec.ofNat 64 (0x100000000 + n)) (keyPad n)

def consumeKey (l : Loader) (w : InitialWorld) (m : Ram) : Ram :=
  let a := source l 2
  let n := (w.payload 3).size
  ramWriteZeros (copyKey m a n) a n

theorem read_empty (m : Ram) (a : Addr) : ramReadBytes m a 0 = ByteArray.empty := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [read_data]
  rfl

theorem copyKey_empty (m : Ram) (a : Addr) : copyKey m a 0 = m := by
  rw [copyKey,read_empty]
  rfl

theorem copyKey_eq (hw : valid w) (x : Module l w m 2 a (w.payload 3)) :
    copyKey m a (w.payload 3).size = installWorldPayloads w m := by
  have ⟨len,bound,_⟩ := key_length hw
  rw [copyKey,x.read,bytes_put,writeZeros_eq,addr_nat (by omega),payload_install hw,len]
  rfl

theorem payload_prefix (hw : valid w) (h : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig m) :
    PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig (installWorldPayloads w m) := by
  apply transfer h
  apply (payload_frame hw m).mono
  intro p hp
  have out : ¬ (0x100000000 ≤ p.toNat ∧ p.toNat < 0x100000000 + 43 * 2^30) :=
    fun hit => hp (.inr (.inr (.inr (.inl hit))))
  omega

structure KeyPost (w : InitialWorld) (l : Loader) (m r : Ram) : Prop where
  scrub : Zeroed r ⟨source l 2, (w.payload 3).size⟩
  high : Frame c6iMetalLayout.ramfsPool.contains (installWorldPayloads w m) r
  later : ∀ {i a bytes}, Module l w m i a bytes → i ≠ 2 → Contents r a bytes
  kept : Frame (fun p => ¬ c6iMetalLayout.ramfsPool.contains p ∧ ¬ ScrubSourceByte w l p) m r
  safe : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l m r

theorem consumeKey_post (hw : valid w) (h : l.Valid w e m) :
    KeyPost w l m (consumeKey l w m) := by
  obtain ⟨a,key⟩ := host h
  have lo : a.toNat + (w.payload 3).size ≤ 0x40000000 := safe_bound key.safe
  have erase := erase_host key (payload_prefix hw (LoaderSpan.initial w l m))
  have pool : Frame (fun p => ¬ c6iMetalLayout.ramfsPool.contains p) m (installWorldPayloads w m) := by
    apply (payload_frame hw m).mono
    intro p hp
    change ¬ (0x100000000 ≤ p.toNat ∧ p.toNat < 0x100000000 + 43 * 2^30) at hp
    omega
  rw [consumeKey,source_eq key,copyKey_eq hw key]
  refine ⟨?_,Frame.zeros _ ⟨key.fits,?_⟩,?_,?_,erase.1⟩
  · rw [source_eq key]
    exact erase.2
  · intro p hp
    exact .inr (Nat.le_trans lo (Nat.le_trans (by decide : 0x40000000 ≤ 0x100000000) hp.1))
  · intro j b data y ne
    apply y.toContents.frame
    refine Frame.trans (pool.mono ?_) (Frame.zeros _ (key.apart y h (Ne.symm ne)))
    intro p hp hit
    have top : b.toNat + data.size ≤ 0x40000000 := safe_bound y.safe
    have bot : 0x100000000 ≤ p.toNat := hit.1
    have : p.toNat < b.toNat + data.size := hp.2
    omega
  · refine Frame.trans (pool.mono fun _ hp => hp.1) (Frame.zeros _ ⟨key.fits,?_⟩)
    intro p hp
    have out : ¬ (a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + (w.payload 3).size) :=
      fun hit => hp.2 ⟨a,key.source,hit⟩
    omega

end Kernel.Proofs.Direct.PrepMemory
