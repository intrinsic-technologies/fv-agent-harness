import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.LoaderSpanMemory
import Kernel.Proofs.BootFrames

namespace Kernel.Proofs.Direct.RoleLoader

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Role where
  | service
  | tools
  | core

def Role.slot : Role → Fin 16
  | .service => 0
  | .tools => 1
  | .core => 2

def Role.bytes (r : Role) (w : InitialWorld) : ByteArray :=
  match r with
  | .service => w.elfService
  | .tools => w.elfTools
  | .core => w.elfController

def Role.source : Role → Addr
  | .service => 0x900000
  | .tools => 0xb00000
  | .core => 0xd00000

def Role.desc : Role → Addr
  | .service => 0x802000
  | .tools => 0x802010
  | .core => 0x802030

def Region (r : Role) (p : Addr) : Prop :=
  (r.desc.toNat ≤ p.toNat ∧ p.toNat < r.desc.toNat + 8) ∨
  (r.source.toNat ≤ p.toNat ∧ p.toNat < r.source.toNat + 0x180000)

def Area (p : Addr) : Prop :=
  (0x802000 ≤ p.toNat ∧ p.toNat < 0x802040) ∨ (0x900000 ≤ p.toNat ∧ p.toNat < 0xe80000)

structure Image (w : InitialWorld) (r : Role) (m : Ram) : Prop where
  elf : ValidUserElf (r.bytes w)
  contents : LoaderSpan.Contents m r.source (r.bytes w)
  low : BusMemory.ValueAt m r.desc (BitVec.ofNat 32 r.source.toNat)
  high : BusMemory.ValueAt m (r.desc + 4) (BitVec.ofNat 32 (r.source.toNat + (r.bytes w).size))

variable {w : InitialWorld} {r : Role} {m t : Ram} {b : PlatformState} {e : PlatformEnv}

theorem Role.elf (r : Role) (hw : valid w) : ValidUserElf (r.bytes w) := by
  cases r
  · exact hw.1.serviceElfValid
  · exact hw.1.toolsElfValid
  · exact hw.1.controllerElfValid

theorem Role.bounds (r : Role) :
    0x802000 ≤ r.desc.toNat ∧ r.desc.toNat + 8 ≤ 0x802040 ∧
    0x900000 ≤ r.source.toNat ∧ r.source.toNat + 0x180000 ≤ 0xe80000 := by
  cases r <;> decide

theorem region_area (r : Role) (p : Addr) (h : Region r p) : Area p := by
  have := r.bounds
  unfold Region at h
  unfold Area
  omega

theorem Image.frame (h : Image w r m) (hf : Frame (Region r) m t) : Image w r t := by
  obtain ⟨_,hd,_,_⟩ := r.bounds
  refine ⟨h.elf,h.contents.frame (hf.mono ?_),h.low.frame hf ?_,h.high.frame hf ?_⟩
  · intro p hp
    change r.source.toNat ≤ p.toNat ∧ p.toNat < r.source.toNat + (r.bytes w).size at hp
    have := h.elf.2.1
    exact .inr (by omega)
  · intro i hi
    left
    rw [addr_sum _ _ (by omega)]
    omega
  · intro i hi
    left
    have eq : (r.desc + 4).toNat = r.desc.toNat + 4 := addr_sum r.desc 4 (by omega)
    rw [addr_sum _ _ (by omega)]
    omega

theorem written32 (m : Ram) (a : Addr) (n : Nat) :
    BusMemory.ValueAt (ramWriteU32 m a n.toUInt32) a (BitVec.ofNat 32 n) := by
  let bus : Uart.Bus := ⟨m,0,[],[]⟩
  have h := BusMemory.store_value bus a (BitVec.ofNat 32 n) (by decide)
  rw [BusMemory.write_dword] at h
  exact h

def putDesc (w : InitialWorld) (r : Role) (m : Ram) : Ram :=
  ramWriteU32 (ramWriteU32 m r.desc r.source.toNat.toUInt32)
    (r.desc + 4) (r.source.toNat + (r.bytes w).size).toUInt32

theorem putDesc_frame {P : Addr → Prop} (w : InitialWorld) (m : Ram)
    (sep : Apart P r.desc 8) : Frame P m (putDesc w r m) :=
  Frame.add32 (sep.sub 4 4 (by decide) (by decide)) (Frame.u32 _ _ (sep.first 4 (by decide)))

theorem putDesc_image (hw : valid w) (contents : LoaderSpan.Contents m r.source (r.bytes w)) :
    Image w r (putDesc w r m) := by
  obtain ⟨_,hd,hs,_⟩ := r.bounds
  refine ⟨r.elf hw,contents.frame (putDesc_frame w m ?_),?_,written32 _ _ _⟩
  · refine ⟨by omega,?_⟩
    intro p hp
    have lo : r.source.toNat ≤ p.toNat := hp.1
    exact .inr (by omega)
  · have hf : Frame (fun p => p.toNat < r.desc.toNat + 4)
        (ramWriteU32 m r.desc r.source.toNat.toUInt32) (putDesc w r m) := by
      have eq : (r.desc + 4).toNat = r.desc.toNat + 4 := addr_sum r.desc 4 (by omega)
      exact Frame.u32 _ _ ⟨by omega,fun _ hp => .inl (by omega)⟩
    apply (written32 _ _ _).frame hf
    intro i hi
    rw [addr_sum _ _ (by omega)]
    omega

def firstPair (w : InitialWorld) (m : Ram) : Ram :=
  putDesc w .tools (putDesc w .service
    (ramWriteBytes (ramWriteBytes m 0x900000 w.elfService) 0xb00000 w.elfTools))

theorem firstPair_images (hw : valid w) (m : Ram) :
    Image w .service (firstPair w m) ∧ Image w .tools (firstPair w m) := by
  have hs := hw.1.serviceElfValid.2.1
  have ht := hw.1.toolsElfValid.2.1
  let x := ramWriteBytes m 0x900000 w.elfService
  let y := ramWriteBytes x 0xb00000 w.elfTools
  have s : LoaderSpan.Contents x 0x900000 w.elfService :=
    LoaderSpan.written _ _ _ (show 0x900000 + w.elfService.size ≤ 2^64 by omega)
  have t : LoaderSpan.Contents y 0xb00000 w.elfTools :=
    LoaderSpan.written _ _ _ (show 0xb00000 + w.elfTools.size ≤ 2^64 by omega)
  have keep : Frame (PhysRange.mk 0x900000 w.elfService.size).contains x y := by
    refine Frame.bytes _ _ ⟨show 0xb00000 + w.elfTools.size ≤ 2^64 by omega,?_⟩
    intro p hp
    have hi : p.toNat < 0x900000 + w.elfService.size := hp.2
    exact .inl (show p.toNat < 0xb00000 by omega)
  constructor
  · refine (putDesc_image (r := .service) hw (s.frame keep)).frame (putDesc_frame w _ ?_)
    refine ⟨by decide,?_⟩
    intro p hp
    simp [Region,Role.desc,Role.source] at hp ⊢
    omega
  · refine putDesc_image (r := .tools) hw (t.frame (putDesc_frame w _ ?_))
    refine ⟨by decide,?_⟩
    intro p hp
    have lo : 0xb00000 ≤ p.toNat := hp.1
    exact .inr (show 0x802000 + 8 ≤ p.toNat by omega)

end Kernel.Proofs.Direct.RoleLoader
