import Kernel.Proofs.NicBarHeaderGroup
import Kernel.Proofs.NicBarGroupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Header
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (Output)
open EntryRestore.Handoff (StringStep)
open LoaderBoundary.Direction (Guard mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Route (p pc more stop : Addr) (op : UInt8) : Prop extends Sites p op where
  validate : GroupRoute (checkGroupPc p) pc (testPc p) more stop op

omit [Kernel.Proofs.NetworkConfig] in
theorem firstRoute : Route 0x2091e9 0x209256 0x209217 0x20926f 0xc3 :=
  ⟨first,firstGroup⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem secondRoute : Route 0x209331 0x20939e 0x20935f 0x2093c6 0xc0 :=
  ⟨second,secondGroup⟩

def emptyRegs (r : Regs) := Vector.set (Vector.set r 2 2) 6 0

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {p pc more stop : Addr} {op : UInt8} {h i j k : Nat} {up : Bool}
  {b x y a : PlatformState} {v : View}

omit [Kernel.Proofs.NetworkConfig] in
private theorem clearAfterMark {a : Addr} {r : Regs} {f : Addr} {m : Ram}
    (site : Site a (Form.xor32 0xf6)) :
    Guard 1 ⟨a,r,f,m⟩ (Output (a+2) (Vector.set r 6 0) m) := by
  refine .issue (mark _ _ _ (payloadSite site (by decide) (by decide))
    (by intro u _; exact dfBit_store _ u.flags)) rfl trivial (fun _ => .nil) fun q => ?_
  let old := r[6].setWidth 32
  let flags := (xorSpec (oracleBit q.oracle) old old).2.store f
  change Guard 0 ⟨a+2,Vector.set r 6
    ((xorSpec (oracleBit q.oracle) old old).1.setWidth 64),flags,m⟩ _
  rw [Form.xor_self]
  exact .done ⟨rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Sites.emptyGuard (code : Sites p op) (ip : v.pc = markPc p) :
    Guard 2 v (Output (testPc p) (emptyRegs v.regs) v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite code.empty (by decide) (by decide))
      (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun _ => ?_
  let r := Vector.set v.regs 2 (2#64)
  change Guard 1 ⟨markPc p+5,r,v.flags,v.ram⟩ _
  exact clearAfterMark (r := r) code.clear

theorem Route.emptyPlan (code : Route p pc more stop op) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (ip : x.cpu.RIP = markPc p) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 4 i x
      (fun j y => GroupSpan w e sig i x j y ∧ y.cpu.RIP = stop ∧ y.cpu.GPR = emptyRegs x.cpu.GPR) := by
  have cert := code.toSites.emptyGuard (v := view x) ip
  apply (groupRegisters (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.2.2)).bind (m := 2)
  rintro k a ⟨part,u,⟨next,regs,_⟩,mt⟩
  obtain ⟨d,tail⟩ := code.validate.tail
  have eq : a.cpu.GPR = emptyRegs x.cpu.GPR := mt.regs.trans regs
  have si : a.cpu.GPR[6] = 0 := by simp [eq,emptyRegs]
  have endCert := groupRejectGuard (v := view a) tail (mt.pc.trans next) si
  apply (groupRegisters (i := k) (sig := sig) he part.ready endCert (fun _ post => post.2.2)).weaken
  rintro j y ⟨last,z,⟨addr,same,_⟩,matchesY⟩
  exact ⟨part.trans last,matchesY.pc.trans addr,matchesY.regs.trans (same.trans eq)⟩

structure Iteration (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p pc more stop : Addr) (op : UInt8) (h : Nat) (up : Bool)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  string : StringStep x y
  control : ControlRun h up e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  path : ∃ k a, Probe w e sig p op h up i x k a ∧
    ((GroupSpan w e sig k a j y ∧ y.cpu.RIP = stop ∧ y.cpu.GPR = emptyRegs a.cpu.GPR ∧
        ∃ t s, i ≤ t ∧ t < k ∧ ControlRun h up e sig i x t s ∧ s.nic.dev.ctrl.produced = h) ∨
      ∃ l z, GroupRead w e sig p op h up k a l z ∧
        GroupResult w e sig pc (testPc p) more stop op h up l z j y)

theorem Iteration.rx (out : Iteration w e sig p pc more stop op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : RunService.BootRx e sig b j y := by
  obtain ⟨_,_,before,rest⟩ := out.path
  rcases rest with ⟨tail,_⟩|⟨_,_,load,group⟩
  · exact tail.rx (before.rx rx)
  · exact group.rx (load.rx (before.rx rx))

theorem Route.plan (code : Route p pc more stop op) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (pre : Start p op h up x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Iteration w e sig p pc more stop op h up i x) := by
  apply (code.toSites.probe (i := i) (sig := sig) he ready pre).plan.bind
  intro k a look
  rcases look.route with ⟨ip,empty⟩|⟨ip,used,flags⟩
  · apply (code.emptyPlan (i := k) (sig := sig) he look.ready ip).plan.weaken
    rintro j y ⟨last,pc',regs⟩
    obtain ⟨run,paid⟩ := look.control.state.throughQuiet last.path
    exact ⟨last.ready,look.string.trans last.string,look.control.trans run,paid.trans look.credits,
      k,a,look,.inl ⟨last,pc',regs,empty⟩⟩
  apply (code.toSites.readGroup he pre look ip used flags).plan.bind
  intro l z read
  apply (code.validate.plan (i := l) (sig := sig) he read.ready read.input).weaken
  intro j y post
  exact ⟨post.ready,look.string.trans (read.string.trans post.string),
    look.control.trans (read.control.trans post.control),post.credits.trans
      (read.credits.trans look.credits),k,a,look,.inr ⟨l,z,read,post⟩⟩

end Kernel.Proofs.Direct.NicBar.Header
