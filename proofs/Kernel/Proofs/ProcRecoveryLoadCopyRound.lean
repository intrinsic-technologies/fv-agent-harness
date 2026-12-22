import Kernel.Proofs.ProcRecoveryLoadMemcpy
import Kernel.Proofs.ProcRecoveryLoadFill

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Prepared (w : InitialWorld) (r : RoleLoader.Role) (i : Fin 16)
    (s src : Addr) (j : Nat) (m t : Ram) : Prop where
  space : Space i t
  module : Source.Module w r src t
  valid : PhdrValid m (phAt j) (elfSrcSize t src)
  fields : Fields s j m t
  source : memLoad t (s-56) 64 = src
  mapped : ∀ done : Addr, done.toNat < (phMemsz m (phAt j)).toNat →
    Small (done+phVa m (phAt j)) ∧ Mapped t i (done+phVa m (phAt j))

def fileCost (count : Addr) := 10 + (11 + (2 + memcpyCost count))

def fragmentCost (va len filesz done : Addr) :=
  let n := copyCount va len filesz done
  54 + (10 + if filesz.toNat ≤ done.toNat then fillCost n else fileCost n)

variable {i : Fin 16} {s src info done len va off filesz : Addr} {x y z : View}
  {w : InitialWorld} {D : Addr → Prop} {j : Nat} {m t q : Ram} {r : RoleLoader.Role}

theorem readFile (hw : valid w) (h : Caller i s src info x)
    (a : Clipped i s done len va filesz y z)
    (im : Source.Module w r src y.ram) (srcWord : memLoad y.ram (s-56) 64 = src)
    (pos : memLoad y.ram (s-88) 64 = off) (early : done.toNat < filesz.toNat)
    (c : CopyStep va len off filesz (elfSrcSize y.ram src) done (copyCount va len filesz done))
    (back : UserRun.SlotBacked y.ram i) :
    let n := copyCount va len filesz done
    HighCert.PublicTrack w D (journal i) (fileCost n) z (Progress i s (done+n) y) := by
  have fit := fileSize c early
  dsimp only [fileCost]
  refine (HighCert.PublicTrack.ofDirect (selectFile a early c)).bind fun _ b => ?_
  refine (HighCert.PublicTrack.ofDirect (rangeCheck h b pos srcWord fit)).bind fun _ f => ?_
  refine (HighCert.PublicTrack.ofDirect (moduleBranch f im.kind)).bind fun _ g => ?_
  rw [im.size] at fit
  exact (copyModule hw h g srcWord im fit (target i c) back).weaken fun _ res => res.1

theorem copyRound (hw : valid w) (h : Caller i s src info x)
    (a : CopyHead i s done y) (p : Prepared w r i s src j m y.ram)
    (more : done.toNat < (phMemsz m (phAt j)).toNat) :
    let va := phVa m (phAt j)
    let len := phMemsz m (phAt j)
    let filesz := phFilesz m (phAt j)
    HighCert.PublicTrack w D (journal i) (fragmentCost va len filesz done) y
      (Progress i s (done + copyCount va len filesz done) y) := by
  obtain ⟨small,mapped⟩ := p.mapped done more
  have c := copy_step p.valid more
  dsimp only [fragmentCost]
  refine (HighCert.PublicTrack.ofDirect
    (lookup h a more p.fields.len p.fields.va p.space small mapped)).bind fun _ b => ?_
  refine (HighCert.PublicTrack.ofDirect (clip h b small p.fields.file)).bind fun _ f => ?_
  split
  · rename_i zero
    exact (fill hw h f zero (target i c) p.space.backed).weaken fun _ res => res.1
  · rename_i early
    exact readFile hw h f p.module p.source p.fields.off (Nat.lt_of_not_ge early) c p.space.backed

theorem Prepared.after (h : Caller i s src info x) (p : Prepared w r i s src j m t)
    (a : Transfer i s t q) : Prepared w r i s src j m q := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  have desc : Frame (Window src.toNat 24) t q := by
    refine a.frame.mono ?_
    intro addr hp
    unfold Window at hp
    unfold offCopy offLookup data Window
    omega
  have region := h.srcRange
  refine ⟨a.space h p.space,?_,?_,p.fields.frame h ?_,?_,?_⟩
  · refine p.module.frame (a.frame.mono ?_) desc region.2.1 region.1
    intro addr hp
    have ar := RoleLoader.region_area r addr hp
    unfold RoleLoader.Area at ar
    unfold offCopy offLookup data Window
    omega
  · rw [size_frame desc region.2.1 region.1]
    exact p.valid
  · refine a.frame.mono ?_
    intro addr hp
    unfold spills Window at hp
    unfold offCopy offLookup data Window
    omega
  · have area : Inside (offCopy i s) (s-56) 8 := by
      have low : Inside (offLookup s) (s-56) 8 := h.offLookup 56 (by decide)
      refine ⟨low.1,low.2.1,?_⟩
      intro addr l u
      have bound := low.1
      refine ⟨low.2.2 addr l u,?_⟩
      unfold data Window
      omega
    exact (a.frame.load (n := 64) area).trans p.source
  · intro cur fit
    obtain ⟨sm,old⟩ := p.mapped cur fit
    exact ⟨sm,old.frame sm ((a.tables h).mono fun p hp => .inl (UserState.pages_area i p hp))⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
