import Harness.Proofs.ProcessToolsView
import Kernel.Spec.Guarantees.ProcessView.Images
import Harness.Proofs.ToolsSharedExecution

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Kernel.Spec.Elf Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Runtime Harness.Proofs.KernelSupport.LifterPaging
open JobChannel.Startup ToolsShared

variable {r : KernelRun} {k n j : Nat} {m : Ram}

theorem projectedOfRoot (user : User r.state j 1)
    (root : (r.state j).cpu.CR3 = c6iMetalLayout.slotPml4 1) :
    At r j 1 (atSlot r j) := by
  refine ⟨user.1,root,rfl,rfl,?_⟩
  intro x hx
  rw [← phys_eq]
  exact (mapped_read (atSlot r j).external
    (Window.translates.mpr ⟨hx,rfl⟩ : (Window.view home pages).vaToPa x = some (phys x))).symm

theorem projected (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : j ≤ k+n) (user : User r.state j 1) :
    At r j 1 (atSlot r j) :=
  projectedOfRoot user (pv.root 1 j lo hi user)

private theorem headersOf {img : ByteArray} (bytes : ∀ n, baByte img n = ToolsElf.atOffset n) :
    elfPhCount img = 5 ∧ elfEntry img = 0x100000000 ∧
    parsePhdr img 0 = ⟨1,5,0x1000,0x100000000,0x100000000,0x2324,0x2324⟩ ∧
    parsePhdr img 1 = ⟨1,4,0x4000,0x100003000,0x100003000,0x8670,0x8670⟩ ∧
    parsePhdr img 2 = ⟨1,6,0xd000,0x10000c000,0x10000c000,0xb8,0x3a2d0⟩ ∧
    parsePhdr img 3 = ⟨1,4,0xe000,0x100047000,0x100047000,0x68320,0x68320⟩ ∧
    (parsePhdr img 4).isLoad = false := by
  simp only [elfPhCount,elfEntry,parsePhdr,elfPhOff,baU64LE,baU32LE,baU16LE,bytes]
  decide +kernel

private theorem presentOf {img : ByteArray} (bytes : ∀ n, baByte img n = ToolsElf.atOffset n)
    (p : Nat) : Present img p ↔ pages p = true := by
  obtain ⟨count,_,text,ro,data,compiler,stack⟩ := headersOf bytes
  rw [pages,decide_eq_true_eq]
  constructor
  · rintro (s | ⟨i,hi,v,cov,rfl⟩)
    · exact Or.inr s
    rw [count] at hi
    unfold covers at cov
    unfold USER_VA_BASE
    rcases i with _ | _ | _ | _ | _ | i
    · rw [text] at cov; dsimp only at cov; omega
    · rw [ro] at cov; dsimp only at cov; omega
    · rw [data] at cov; dsimp only at cov; omega
    · rw [compiler] at cov; dsimp only at cov; omega
    · exact False.elim (Bool.false_ne_true (stack.symm.trans cov.1))
    · omega
  · rintro (hp | s)
    · right
      by_cases a : p < 3
      · refine ⟨0,by rw [count]; decide,0x100000000 + p*4096,?_,?_⟩
        · rw [text]; exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩
        · unfold USER_VA_BASE; omega
      by_cases b : p < 12
      · refine ⟨1,by rw [count]; decide,0x100000000 + p*4096,?_,?_⟩
        · rw [ro]; exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩
        · unfold USER_VA_BASE; omega
      by_cases c : p < 0x47
      · refine ⟨2,by rw [count]; decide,0x100000000 + p*4096,?_,?_⟩
        · rw [data]; exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩
        · unfold USER_VA_BASE; omega
      refine ⟨3,by rw [count]; decide,0x100000000 + p*4096,?_,?_⟩
      · rw [compiler]; exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩
      · unfold USER_VA_BASE; omega
    · exact Or.inl s

theorem present_iff (p : Nat) : Present ToolsElf.image p ↔ pages p = true :=
  presentOf ToolsElf.byte p

theorem physical {i : Fin 16} {v : Nat} {p q : Word} {a b : Bool}
    (x : userByteAddress m i v a p) (y : userByteAddress m i v b q) : p = q := by
  unfold userByteAddress at x y
  split at x
  · rename_i eq
    rw [eq] at y
    exact x.2.2.2.2.trans y.2.2.2.2.symm
  · rename_i eq
    rw [eq] at y
    exact x.2.2.2.trans y.2.2.2.symm
  · contradiction

private theorem atOffset {x y : PlatformState} (window : InitialWindow x.cpu.external 1 ToolsElf.image)
    (frame : Unchanged 1 x y) (i : Nat) (hi : i < 2^26) (mapped : pages (i/4096) = true) :
    let p := c6iMetalLayout.slotBase 1 + BitVec.ofNat 64 i
    userByteAddress y.cpu.external 1 (USER_VA_BASE+i) true p ∧
      PhysicalMemory.read y.cpu.external p = PhysicalMemory.read x.cpu.external p ∧
      (PhysicalMemory.read y.cpu.external p).isSome := by
  obtain ⟨walk,res⟩ := window.resident i hi ((present_iff _).mpr mapped)
  have eq := frame.bytes _ (userByteAddress_in_slot walk) (fun bad => bad)
  exact ⟨(frame.mappings _ _ _).mp walk,eq,eq.symm ▸ res⟩

private theorem fileByte {x y : PlatformState} (window : InitialWindow x.cpu.external 1 ToolsElf.image)
    (frame : Unchanged 1 x y) (i : Nat) (hi : i < 0xaf320) (b : UInt8)
    (hit : userMappedByte x.cpu.external (0x100000000+i) b 1) :
    PhysicalMemory.read y.cpu.external (c6iMetalLayout.slotBase 1 + BitVec.ofNat 64 i) = some b := by
  obtain ⟨_,_,walk,rd⟩ := hit
  obtain ⟨map,eq,_⟩ := atOffset window frame i (by omega) (by rw [pages,decide_eq_true_eq]; omega)
  rw [eq,physical ((frame.mappings _ _ _).mpr map) walk,rd]

theorem firstImage {x y : PlatformState} (window : InitialWindow x.cpu.external 1 ToolsElf.image)
    (loaded : Kernel.Spec.Guarantees.ProcessView.Loaded x.cpu.external 1 ToolsElf.image)
    (frame : Unchanged 1 x y) : SlotImage y.cpu.external := by
  obtain ⟨count,_,text,ro,data,compiler,stack⟩ := headersOf ToolsElf.byte
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have src := loaded 0 (by rw [count]; decide) (0x100000000+i)
      (by rw [text]; exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩) (by
        intro j lt bound cov
        rw [count] at bound
        rcases j with _ | _ | _ | _ | _ | j
        · omega
        · rw [ro] at cov; have := cov.2.1; dsimp at this; omega
        · rw [data] at cov; have := cov.2.1; dsimp at this; omega
        · rw [compiler] at cov; have := cov.2.1; dsimp at this; omega
        · exact Bool.false_ne_true (stack.symm.trans cov.1)
        · omega)
    simp only [text,Nat.add_sub_cancel_left,ite_eq_left hi] at src
    rw [phys_eq,KernelRamfs.userByte,Nat.add_zero,
      show (0x100000000 : Word).toNat - 2^32 = 0 from rfl]
    rw [show c6iMetalLayout.slotBase 1 + BitVec.ofNat 64 0 = c6iMetalLayout.slotBase 1 from rfl]
    exact fileByte window frame i (by omega) _ src
  · intro i hi
    have src := loaded 1 (by rw [count]; decide) (0x100003000+i)
      (by rw [ro]; exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩) (by
        intro j lt bound cov
        rw [count] at bound
        rcases j with _ | _ | _ | _ | _ | j
        · omega
        · omega
        · rw [data] at cov; have := cov.2.1; dsimp at this; omega
        · rw [compiler] at cov; have := cov.2.1; dsimp at this; omega
        · exact Bool.false_ne_true (stack.symm.trans cov.1)
        · omega)
    simp only [ro,Nat.add_sub_cancel_left,ite_eq_left hi] at src
    rw [phys_eq,KernelRamfs.userByte,Nat.add_zero,BitVec.add_assoc,← BitVec.ofNat_add,
      show (0x100003000 : Word).toNat - 2^32 = 0x3000 from rfl]
    exact fileByte window frame (0x3000+i) (by omega) _ (by
      rw [← Nat.add_assoc]; exact src)
  · intro i hi
    have src := loaded 3 (by rw [count]; decide) (0x100047000+i)
      (by rw [compiler]; exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩) (by
        intro j lt bound cov
        rw [count] at bound
        obtain rfl : j = 4 := by omega
        exact Bool.false_ne_true (stack.symm.trans cov.1))
    simp only [compiler,Nat.add_sub_cancel_left,ite_eq_left hi] at src
    rw [phys_eq,KernelRamfs.userByte,Nat.add_zero,BitVec.add_assoc,← BitVec.ofNat_add,
      show (0x100047000 : Word).toNat - 2^32 = 0x47000 from rfl]
    exact fileByte window frame (0x47000+i) (by omega) _ (by
      rw [← Nat.add_assoc]; exact src)
  · intro x hx
    rw [phys_eq,KernelRamfs.userByte,Nat.add_zero]
    unfold Area at hx
    exact (atOffset window frame (x.toNat - 2^32) (by omega)
      (by rw [pages,decide_eq_true_eq]; omega)).2.2

theorem firstVisit (pv : ToolsView r k n)
    (pin : r.world.elfTools = ToolsElf.image) (lo : k ≤ j) (hi : j ≤ k+n)
    (first : FirstVisit r.state 1 j) :
    At r j 1 (atSlot r j) ∧ Fresh (r.state j) 0x100000000 0x103feffc0 ∧
      SlotImage (atSlot r j).external.ram := by
  have img : image r.world 1 = ToolsElf.image := pin
  obtain ⟨fresh,frame⟩ := pv.launch.initial 1 (by decide) j hi first
  have win := pv.launch.window 1 (by decide)
  have load := pv.launch.loaded 1 (by decide)
  rw [img,(headersOf ToolsElf.byte).2.1] at fresh
  rw [img] at win load
  exact ⟨projected pv lo hi first.1,fresh,firstImage win load frame⟩

theorem loaded_data (load : Kernel.Spec.Guarantees.ProcessView.Loaded m 1 ToolsElf.image)
    (a : Nat) (low : 0xc000 ≤ a) (high : a < 0xc0b8) :
    userMappedByte m (0x100000000+a) (ToolsElf.atOffset (0x1000+a)) 1 := by
  obtain ⟨count,_,_,_,data,compiler,stack⟩ := headersOf ToolsElf.byte
  have src := load 2 (by rw [count]; decide) (0x100000000+a)
    (by rw [data]; exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩) (by
      intro t lt bound cov
      rw [count] at bound
      rcases (show t = 3 ∨ t = 4 by omega) with rfl | rfl
      · rw [compiler] at cov; have := cov.2.1; dsimp at this; omega
      · exact Bool.false_ne_true (stack.symm.trans cov.1))
  simp only [data,ite_eq_left (show 0x100000000+a-0x10000c000 < 0xb8 by omega),
    show 0xd000+(0x100000000+a-0x10000c000) = 0x1000+a by omega,ToolsElf.byte] at src
  exact src

theorem first_data (pv : ToolsView r k n)
    (pin : r.world.elfTools = ToolsElf.image) (hi : j ≤ k+n)
    (first : FirstVisit r.state 1 j) (a : Nat) (low : 0xc000 ≤ a) (high : a < 0xc0b8) :
    userMappedByte (r.state j).cpu.external (0x100000000+a) (ToolsElf.atOffset (0x1000+a)) 1 := by
  have frame := (pv.launch.initial 1 (by decide) j hi first).2
  have load := pv.launch.loaded 1 (by decide)
  rw [show image r.world 1 = ToolsElf.image from pin] at load
  obtain ⟨w,p,map,read⟩ := loaded_data load a low high
  have eq := frame.bytes _ (userByteAddress_in_slot map) (fun h => h)
  exact ⟨w,p,(frame.mappings _ _ _).mp map,eq.trans read⟩

end JobChannel.HTTPS.Agent.ProcessTools
