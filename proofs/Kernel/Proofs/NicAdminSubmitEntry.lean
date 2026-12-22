import Kernel.Proofs.NicAdminStartSubmit
import Kernel.Proofs.NicAdminReady
import Kernel.Proofs.FlowCertSubmitTest
import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.EntryRestoreStringClock

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
boundary_direction NicAdmin.Submit.start
end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {s a ret p : Addr} {i h n : Nat}
  {x y : View} {cmd : ByteArray}

def Kept (w : InitialWorld) (s a p : Addr) :=
  Resume.StableByte w p ∧ outside s a p

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.table (hw : valid w) (hs : Slot s) (top : a.toNat+64 ≤ 0x1240000)
    (hp : BootPT.area p) : Kept w s a p := by
  have loc : (s-48).toNat+48 = s.toNat := by
    rcases hs with rfl | rfl | rfl <;> decide
  have bound : s.toNat ≤ 0x1240000 := by
    rcases hs with rfl | rfl | rfl <;> decide
  have byte : (a+3).toNat = a.toNat+3 := addr_sum a 3 (by omega)
  refine ⟨Inputs.stable hw (Inputs.tables hp),?_,?_,?_⟩
  all_goals unfold BootPT.area at hp
  · unfold Window; omega
  · unfold Window; omega
  · rintro rfl; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.command (hw : valid w) (hs : Slot s) (buf : Inside Workspace a 64)
    (sep : s.toNat+8 ≤ a.toNat) (lo : 2 ≤ n) (hi : n < 64) (skip : n ≠ 3) :
    Kept w s a (a + BitVec.ofNat 64 n) := by
  have loc : (s-48).toNat+48 = s.toNat := by
    rcases hs with rfl | rfl | rfl <;> decide
  have bound := buf.1
  have pos := addr_sum a n (by omega)
  have byte : (a+3).toNat = a.toNat+3 := addr_sum a 3 (by omega)
  refine ⟨Inputs.stable hw (.inl (buf.byte n hi)),?_,?_,?_⟩
  · unfold Window; omega
  · unfold Window; omega
  · intro eq
    rw [eq] at pos
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Start.flag (out : Start s a h x y) (hs : Slot s) (buf : Inside Workspace a 64)
    (sep : s.toNat+8 ≤ a.toNat) (byte : peek x.ram (a+3) = some cmd[3]!) :
    memLoad y.ram (a+3) 8 = (cmd[3]! ||| 1).toBitVec := by
  have loc : (s-48).toNat+48 = s.toNat := by
    rcases hs with rfl | rfl | rfl <;> decide
  have bound := buf.1
  have pos : (a+3).toNat = a.toNat+3 := addr_sum a 3 (by omega)
  have away : Inside (fun p => ¬ Window (s-48).toNat 48 p) (a+3) (8/8) := by
    have := buf.2.1
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold Window
    omega
  rw [out.ram,patch_owner,(spill_frame hs x).load (n := 8) away,FlowCert.submitByte byte] <;> rfl

structure Opened (w : InitialWorld) (e : PlatformEnv) (s a ret : Addr)
    (h : Nat) (cmd : ByteArray) (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  strings : StringStep b c
  saved : Saved s ret b.cpu.GPR c.cpu.external
  kept : Frame (Kept w s a) b.cpu.external c.cpu.external
  opcode : memLoad c.cpu.external (a+2) 8 = cmd[2]!.toBitVec
  flag : memLoad c.cpu.external (a+3) 8 = (cmd[3]! ||| 1).toBitVec
  body : ∀ j, 4 ≤ j → j < 64 →
    peek c.cpu.external (a + BitVec.ofNat 64 j) = some cmd[j]!
  pc : c.cpu.RIP = 0x209db9
  offset : c.cpu.GPR[0] = bump (h*64)
  base : c.cpu.GPR[6] = 0x1601000
  ptr : c.cpu.GPR[7] = a
  tag : c.cpu.GPR[13] = bump h
  witness : ∃ y, Start s a h (view b) y ∧ Matches y (view c)

theorem openPlan (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (hs : Slot s) (pc : b.cpu.RIP = 0x209d70) (sp : b.cpu.GPR[4] = s)
    (di : b.cpu.GPR[7] = a) (top : a.toNat+64 ≤ 0x1240000) (sep : s.toNat+8 ≤ a.toNat)
    (tail : memLoad b.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13)
    (back : memLoad b.cpu.external s 64 = ret)
    (bytes : ∀ j, j < 64 → peek b.cpu.external (a + BitVec.ofNat 64 j) = some cmd[j]!) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 25 i b
      (fun _ => Opened w e s a ret h cmd b) := by
  have low : 0x1220000 ≤ s.toNat := by rcases hs with rfl | rfl | rfl <;> decide
  have buf : Inside Workspace a 64 :=
    ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.start (x := view b)
    hs pc sp di buf (by omega) tail hh
  apply (StringStep.guarded (i := i) (sig := sig) he ready.toReady cert.direction).history.weaken
  rintro j c ⟨path,_,str,live,y,out,mt,fr⟩
  have hw := live.cpu.world
  have kept : Frame (Kept w s a) b.cpu.external c.cpu.external :=
    ((out.frame hs buf).mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  have regs : c.cpu.GPR = y.regs := mt.regs
  have final := ready_quiet ready live (path.map fun _ _ _ _ _ q => q.1.1)
    (kept.mono fun _ => Kept.table hw hs top)
  refine ⟨final,str,?_,kept,?_,?_,?_,mt.pc.trans out.pc,?_,?_,?_,?_,y,out,mt⟩
  · apply (out.saved hs buf sep back).frame hs
    apply mt.mem.mono
    intro p hp
    have room : 0x1220000 ≤ (s-48).toNat ∧ (s-48).toNat+56 ≤ 0x1240000 := by
      rcases hs with rfl | rfl | rfl <;> decide
    unfold Window at hp
    exact .inl (.inr (.inl ⟨by omega,by omega⟩))
  · apply FlowCert.submitByte
    exact (kept _ (Kept.command hw hs buf sep (n := 2) (by decide) (by decide)
      (by decide))).trans (bytes 2 (by decide))
  · have addr : Inside Inputs (a+3) (8/8) :=
      (buf.sub 3 1 (by decide)).mono fun _ hp => .inl hp
    exact (mt.mem.load (n := 8) addr).trans (out.flag hs buf sep (cmd := cmd) (bytes 3 (by decide)))
  · intro n lo hi
    exact (kept _ (Kept.command hw hs buf sep (by omega) hi (by omega))).trans (bytes n hi)
  · rw [regs,out.offset]
  · rw [regs,out.base]
  · rw [regs,out.cmd]
  · rw [regs,out.tag]

end Kernel.Proofs.Direct.NicAdmin.Submit
