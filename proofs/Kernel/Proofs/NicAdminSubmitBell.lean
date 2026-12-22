import Kernel.Proofs.NicAdminSubmitStage
import Kernel.Proofs.NicAdminSubmitTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {s a ret : Addr} {h i : Nat} {cmd : ByteArray}

theorem Staged.tail (pre : Staged w e s a ret h cmd b c)
    (hs : Slot s) (sep : s.toNat+8 ≤ a.toNat) (top : a.toNat+64 ≤ 0x1240000)
    (old : memLoad b.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h) :
    memLoad c.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h := by
  have lo : 0x1220000 ≤ (s-48).toNat ∧ 0x1220000 ≤ s.toNat := by
    rcases hs with rfl | rfl | rfl <;> decide
  have addr : (a+3).toNat = a.toNat+3 := addr_sum a 3 (by omega)
  refine (pre.kept.load (n := 16) ⟨by decide,by decide,?_⟩).trans old
  intro p left right
  change 0x62a9e0 ≤ p.toNat at left
  change p.toNat < 0x62a9e2 at right
  refine ⟨Inputs.stable pre.ready.cpu.world (.inl (.inl ⟨by omega,by omega⟩)),?_,?_,?_⟩
  · unfold Window; omega
  · unfold Window; omega
  · rintro rfl; omega

def TailKept (w : InitialWorld) (p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window 0x62a9e0 2 p

omit [Kernel.Proofs.NetworkConfig] in
theorem TailKept.tables (hw : valid w) {p : Addr} (hp : BootPT.area p) : TailKept w p := by
  refine ⟨Inputs.stable hw (Inputs.tables hp),?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

structure AtBell (w : InitialWorld) (e : PlatformEnv) (s a ret : Addr)
    (h : Nat) (cmd : ByteArray) (b c d : PlatformState) : Prop where
  pre : Staged w e s a ret h cmd b c
  ready : NicBar.Ready w e d
  pc : d.cpu.RIP = 0x209e14
  value : d.cpu.GPR[0] = bump (h+1)
  db : d.cpu.GPR[1] = 0xa800002c
  tail : memLoad d.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 (h+1)
  keep : KeepsRegs [0,1] c.cpu.GPR d.cpu.GPR
  strings : StringStep b d
  frame : Frame (TailKept w) c.cpu.external d.cpu.external
  wireBytes : AqBytes d.cpu.external h (wire h cmd)
  data : Frame AdminData b.cpu.external d.cpu.external

theorem Staged.toBell (pre : Staged w e s a ret h cmd b c) (he : EnvValid c6iMetalLayout e)
    (hs : Slot s) (sep : s.toNat+8 ≤ a.toNat) (top : a.toNat+64 ≤ 0x1240000)
    (hh : h < 13) (old : memLoad b.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h)
    (quiet : FlowCert.AdminQuiet c) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 5 i c
      (fun _ d => AtBell w e s a ret h cmd b c d) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.prepareBell (x := view c)
    pre.pc hh (pre.tail hs sep top old)
  apply (StringStep.guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction).history.weaken
  rintro j d ⟨path,_,str,live,y,out,mt,fr⟩
  have plain := path.map (Q := NicExec.Guarded w e sig) fun _ _ _ _ _ u => u.1
  have inputs := AdminInput.guarded plain quiet
  have regs : d.cpu.GPR = y.regs := mt.regs
  rw [out.ram] at fr
  have stable : Frame (TailKept w) c.cpu.external d.cpu.external := by
    refine Frame.trans (Frame.afterWrite c.cpu.external 0x62a9e0 (BitVec.ofNat 16 (h+1)) (.refl _) (by decide) ?_)
      (fr.mono fun _ hp => hp.1)
    exact fun _ hp lo hi => hp.2 ⟨lo,hi⟩
  have next := ready_quiet pre.ready live (plain.map fun _ _ _ _ _ q => q.1)
    (stable.mono fun _ => TailKept.tables live.cpu.world)
  refine ⟨pre,next,mt.pc.trans out.pc,by rw [regs,out.value],by rw [regs,out.db],?_,
    by rw [regs]; exact out.keep,pre.strings.trans str,stable,
    pre.wireBytes.frame (by omega) (inputs.mono fun _ hp => .inl hp),
    pre.data.trans (inputs.mono fun _ hp => hp.input)⟩
  have rd : Inside Inputs 0x62a9e0 2 := by direct_guard []
  exact (fr.load (n := 16) (rd.mono fun _ hp => Inputs.stable live.cpu.world hp)).trans
    (read_back _ _ _ (by decide) (by decide))

end Kernel.Proofs.Direct.NicAdmin.Submit
