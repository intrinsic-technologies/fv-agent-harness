import Kernel.Proofs.ProcRecoveryPreserve
import Kernel.Proofs.ProcRecoverySrcBoot
import Kernel.Proofs.RoleLoaderStack
import Kernel.Proofs.UserMapRunReset
import Kernel.Proofs.UserStateTree
import Kernel.Proofs.UserRunBacking

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.World Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Caller (i : Fin 16) (s src info : Addr) (x : View) : Prop where
  pc : x.pc = 0x2062b0
  sp : x.regs[4] = s+8
  fetch : memLoad x.ram (s+8) 64 = 0x2016fd
  procArg : x.regs[7] = Transport.proc .pinned i
  source : x.regs[6] = src
  infoArg : x.regs[2] = info
  low : 0x123fe40 ≤ s.toNat
  stack : s.toNat+16 ≤ info.toNat
  dest : info.toNat+20 ≤ src.toNat
  high : src.toNat+24 ≤ 0x123fff8
  valid : ValidatedElf x.ram (elfSrcSize x.ram src) info
  layout : UserMap.LayoutWords x.ram
  tree : UserState.Tree x.ram i
  slot : UserRun.SlotBacked x.ram i
  present : Present x.ram

variable {i : Fin 16} {s src info : Addr} {x y : View} {w : InitialWorld} {r : RoleLoader.Role}

theorem pushFrame (c : RoleLoader.LoadCall s x y)
    (hi : s.toNat+16 ≤ 0x123fff8) :
    Frame (fun p => ¬ Window (s.toNat+8) 8 p) x.ram y.ram := by
  have e : (s+8).toNat = s.toNat+8 := addr_sum s 8 (by omega)
  rw [c.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
    fun _ k lo up => k ⟨by omega,by omega⟩

theorem fromCall (c : RoleLoader.LoadCall s x y)
    (bx : x.regs[3] = Transport.proc .pinned i)
    (r15 : x.regs[15] = src) (r14 : x.regs[14] = info)
    (low : 0x123fe40 ≤ s.toNat) (stack : s.toNat+16 ≤ info.toNat)
    (dest : info.toNat+20 ≤ src.toNat) (high : src.toNat+24 ≤ 0x123fff8)
    (valid : ValidatedElf x.ram (elfSrcSize x.ram src) info)
    (layout : UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (slot : UserRun.SlotBacked x.ram i) (present : Present x.ram) :
    Caller i s src info y := by
  have frame := pushFrame c (by omega)
  refine ⟨c.pc,c.rsp,?_,c.procArg.trans bx,c.source.trans r15,c.info.trans r14,
    low,stack,dest,high,?_,layout.frame (frame.mono ?_),tree.frame (frame.mono ?_),?_,?_⟩
  · rw [c.mem,word64_at]; rfl
  · have fs : Frame (Window src.toNat 24) x.ram y.ram :=
      frame.mono (fun _ a b => by unfold Window at a b; omega)
    rw [size_frame fs (by omega) (by omega)]
    refine validated_frame valid (frame.mono ?_) (frame.mono ?_) (by omega) (by omega)
    · intro p a b
      unfold scratch Window at a
      unfold Window at b
      omega
    · intro p a b
      unfold Window at a b
      omega
  · intro p a b
    unfold UserMap.layoutArea Window at a
    unfold Window at b
    omega
  · intro p a b
    have start : ∀ j : Fin 16, 0x1c10000 ≤ (c6iMetalLayout.slotPml4 j).toNat :=
      by decide +kernel
    have := start i
    unfold SlotInit.pages Window at a
    unfold Window at b
    omega
  · intro p hp
    rw [c.mem]
    exact memStore_isSome _ _ _ _ (slot p hp)
  · intro p hp
    rw [c.mem]
    exact memStore_isSome _ _ _ _ (present p hp)

theorem sourceAfter (c : RoleLoader.LoadCall s x y) (h : Caller i s src info y)
    (d : Source.Module w r src x.ram) : Source.Module w r src y.ram := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have frame := pushFrame c (by omega)
  refine d.frame (frame.mono ?_) (frame.mono ?_) (by omega) (by omega)
  · intro p a b
    have region := RoleLoader.region_area r p a
    unfold RoleLoader.Area at region
    unfold Window at b
    omega
  · intro p a b
    unfold Window at a b
    omega

theorem Caller.count (h : Caller i s src info x) :
    ∃ n, ValidatedPhdrs x.ram n (elfSrcSize x.ram src) ∧
      memLoad x.ram (info+16) 32 = BitVec.ofNat 32 n ∧ memLoad x.ram (info+16) 32 ≠ 0 := by
  obtain ⟨_,n,t,v,_⟩ := h.valid
  refine ⟨n,t,v,?_⟩
  have := t.1
  have := t.2.1
  intro bad
  rw [v] at bad
  have eq := congrArg BitVec.toNat bad
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
  change n = 0 at eq
  omega

end Kernel.Proofs.Direct.ProcRecovery.Load
