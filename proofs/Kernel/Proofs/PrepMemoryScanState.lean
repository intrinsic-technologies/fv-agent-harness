import Kernel.Proofs.PrepMemoryOrderStack
import Kernel.Proofs.PrepMapSafe

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r t : Ram} {x y : View}
variable {i : Nat} {a : Addr} {b : ByteArray}

structure ScanSlots (l : Loader) (r : Ram) : Prop where
  count : memLoad r 0x123ffb0 64 = bump l.sources.length
  mods : memLoad r 0x123ffb8 64 = l.mods
  bytes : memLoad r 0x123ffc0 64 = bump (8*l.sources.length)

structure ScanState (w : InitialWorld) (l : Loader) (e : PlatformEnv) (m : Ram)
    (i : Nat) (r : Ram) : Prop where
  loader : l.Valid w e r
  bank : Bank r
  frame : Frame OffStack m r
  slots : ScanSlots l r
  table : Scanned w l i r
  params : PrepParams.Result e r
  ret : memLoad r 0x123fff8 64 = 0x20034b

structure ScanRegs (l : Loader) (i : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  cx : x.regs[1] = l.mods
  dx : x.regs[2] = bump (8*l.sources.length)
  offset : x.regs[12] = bump (8*i)
  index : x.regs[15] = bump i
  si : x.regs[6] = 4096

theorem ScanSlots.frame (s : ScanSlots l r) (fr : Frame topFrame r t) : ScanSlots l t :=
  ⟨(top_load fr (by decide) (by decide)).trans s.count,
    (top_load fr (by decide) (by decide)).trans s.mods,
    (top_load fr (by decide) (by decide)).trans s.bytes⟩

theorem ScanState.advance (s : ScanState w l e m i r) (hi : i < 4)
    (table : Scanned w l (i+1) t) (fr : Frame (unchanged i) r t) (bank : Bank t) :
    ScanState w l e m (i+1) t := by
  have top : Frame topFrame r t := by
    apply fr.mono
    intro p hp
    unfold topFrame Window at hp
    unfold unchanged Window
    omega
  have outer : Frame OutsideStack r t := by
    apply fr.mono
    intro p hp
    unfold OutsideStack Window at hp
    unfold unchanged Window
    omega
  refine ⟨valid_stack s.loader outer,bank,s.frame.trans (outer.mono ?_),s.slots.frame top,table,
    s.params.frame (fr.mono ?_),(caller_ret outer).trans s.ret⟩
  · intro p hp
    unfold OffStack Outside at hp
    unfold OutsideStack Window
    omega
  · intro p hp
    unfold Window at hp
    unfold unchanged Window
    omega

theorem ScanState.zero (s : ScanState w l e m i r) (hi : i < 4)
    (src : Module l w r i a b) (eq : b.size = 0) :
    ScanState w l e m (i+1) (memStore r (spanAddr (4+i)) (0#64)) := by
  have slot := span_nat (i := 4+i) (by omega)
  refine s.advance hi (s.table.empty hi src eq) ?_ (backed_store s.bank _ _)
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo up
  unfold unchanged Window at hp
  omega

theorem ScanState.save (s : ScanState w l e m i r) (hi : i < 4)
    (src : Module l w r i a b) (pos : 0 < b.size) :
    ScanState w l e m (i+1) (saveModule r i a b.size) := by
  refine s.advance hi (s.table.save hi src pos) (saveModule_frame _ hi _ _) ?_
  unfold saveModule saveSpan
  exact backed_store (backed_store (backed_store (backed_store
    (backed_store s.bank _ _) _ _) _ _) _ _) _ _

theorem ScanState.indexed (s : ScanState w l e m l.sources.length r)
    (hw : valid w) : Indexed w l e m r := by
  refine ⟨s.table.files hw s.loader,s.params,?_,s.ret,s.frame,s.bank⟩
  rw [s.slots.count,PrepMap.count s.loader]

end Kernel.Proofs.Direct.PrepMemory
