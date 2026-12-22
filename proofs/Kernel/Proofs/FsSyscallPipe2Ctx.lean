import Kernel.Proofs.FsSyscallPipe2Keep
import Kernel.Proofs.FsSyscallPipe2Mid
import Kernel.Proofs.FsSyscallPipe2Track
import Kernel.Proofs.FsSyscallPipe2Made

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {l l0 : Nat} {i : Fin 16} {U : Fin 4 → Prop} {x : View} {q : Addr}

structure Pipe2Ctx (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (a h : PlatformState)
    (x : View) : Prop where
  hw : valid w
  he : EnvValid c6iMetalLayout e
  rd : SlotModel.Ready w e h
  kc : SlotModel.KernelState h
  io : SlotModel.DwordCompare.Write.Resources h.cpu.external
  dma : FlowCert.DmaBacked h.cpu.external
  image : UserState.Image a.cpu.external
  boot : Frame BootPT.area a.cpu.external h.cpu.external
  root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0
  hm : Direct.restricted w h.cpu.external
  entry : Matches x (view h)
  pc : x.pc = 0x202cc0
  sp : x.regs[4] = 0x123ff18
  ret : memLoad x.ram 0x123ff18 64 = 0x200cae
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i

omit [Kernel.Proofs.NetworkConfig] in
theorem layout_keep (hq : SlotModel.DwordCompare.Write.layoutByte q) : Pipe2Keep i q := by
  have lo : 0x20d000 ≤ q.toNat ∧ q.toNat < 0x20d210 := by
    rcases hq with h1 | h1
    · unfold Window at h1; omega
    · unfold Direct.UserMap.layoutArea Window at h1; omega
  have := i.isLt
  exact ⟨FsRun.Records.input ⟨lo.1,by omega⟩,.inl (by omega),by unfold CallerPrivate Window; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem boot_keep (hq : BootPT.area q) : Pipe2Keep i q := by
  have rg := hq
  unfold BootPT.area at rg
  have := i.isLt
  exact ⟨Direct.Inputs.tables hq,.inr (.inr (.inl hq)),by unfold CallerPrivate Window; omega⟩

theorem pipe2Restricted (hw : valid w) {l2 : Nat}
    (span : Span e sig (Pipe2Tick U w e sig b) l h l2 c) (hm : Direct.restricted w h.cpu.external) :
    Direct.restricted w c.cpu.external :=
  span.fold (fun _ z => Direct.restricted w z.cpu.external) hm
    fun _ _ _ _ prev _ hit => prev.frame ((hit.wide.lite hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))

theorem Pipe2Ctx.at (ctx : Pipe2Ctx w e i a h x) (seg : Pipe2Seg U w e sig b l h l0 c)
    (keep : Frame (Pipe2Keep i) h.cpu.external c.cpu.external) :
    SlotModel.HighCert.Ready w e c ∧ Direct.restricted w c.cpu.external ∧
      (i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some v → v = 0) ∧
      SlotModel.DwordCompare.Write.Resources c.cpu.external ∧ UserState.Image c.cpu.external := by
  have io := ctx.io.keep (keep.mono fun _ hq => layout_keep hq) fun q _ hq => seg.backing q hq
  have dma : FlowCert.DmaBacked c.cpu.external := fun q hq => seg.backing q (ctx.dma q hq)
  have image := seg.ready.image ctx.image (ctx.boot.trans (keep.mono fun _ hq => boot_keep hq))
  refine ⟨SlotModel.HighCert.Ready.ofImage seg.ready image dma,pipe2Restricted ctx.hw seg.body ctx.hm,
    fun z v act => ctx.root z v (by rw [← seg.kept.root]; exact act),io,image⟩

structure Pipe2Done (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (h : PlatformState) (x : View) (l2 : Nat)
    (c : PlatformState) : Prop where
  seg : Pipe2Seg U w e sig b l h l2 c
  pc : (view c).pc = 0x200cae
  sp : (view c).regs[4] = 0x123ff20
  bx : (view c).regs[3] = x.regs[3]
  r15 : (view c).regs[15] = x.regs[15]
  keep : Frame (Pipe2Keep i) h.cpu.external c.cpu.external
  files : FsRun.RuntimeTables w h.cpu.external → FsRun.RuntimeTables w c.cpu.external
  rax : (view c).regs[0] = 0xffffffffffffffea ∨ (view c).regs[0] = 0xfffffffffffffff2 ∨
    (view c).regs[0] = 0xffffffffffffffe8 ∨ (view c).regs[0] = 0
  tab : FsRun.SameChannels h.cpu.external c.cpu.external ∨
    SlotModel.FsRun.Pipe2.Made i h.cpu.external c.cpu.external

theorem Pipe2Done.endAt (d : Pipe2Done U w e sig b i l h x l0 c) (mt : Matches x (view h)) :
    EndAtW w e sig b i l h l0 c := by
  have hr : (view h).regs = x.regs := mt.regs
  exact EndAtW.ofSeg d.seg d.pc d.sp (by rw [hr]; exact d.bx) (by rw [hr]; exact d.r15) d.keep d.files

omit [Kernel.Proofs.NetworkConfig] in
theorem saved_inputs (p : Addr) (lo : 0x123fee8 ≤ p.toNat) (hi : p.toNat < 0x123ff20) : Inputs p :=
  SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))

end Kernel.Proofs.Direct.RunGuardCold.Fresh
