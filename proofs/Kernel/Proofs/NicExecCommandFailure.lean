import Kernel.Proofs.NicExecCommandAdvance
import Kernel.Proofs.NicExecRssReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k l h t start : Nat} {regs r : Regs}
  {sp ptr dst ret p : Addr} {m n : Ram}

structure Failed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (i : Nat) (x : PlatformState) : Prop where
  pre : RunGuardCold.AdminPrefix w e sig b i x
  tables : UserRun.TableFrame b x
  report : BootPair.BeforeReport w e sig b t i x
  files : BootPair.BootFiles w x.cpu.external
  strings : EntryRestore.Handoff.StringReady x
  tx : EgressRun.BeforeTx e sig b i x
  mac : EgressRun.Adopted w e sig b i
  ready : NicBar.Ready w e x
  off : memLoad x.cpu.external 0x62a9d8 32 = 0
  saved : NicExec.Saved regs x.cpu.external
  sp : x.cpu.GPR[4] = 0x123fe90
  pc : x.cpu.RIP = 0x208ed0
  bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11

def Outcome (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (start k : Nat) (z : PlatformState) : Prop :=
  Failed w e sig b t regs k z ∨
  ∃ i x r, Cursor w e sig b t regs start 10 i x ∧ Queue.PostedRss w e sig b r i x k z ∧
    Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z ∧ r[5] = 0x123ffd0

theorem Returned.failure (q : Returned w e sig sp ptr dst ret h i x j y)
    (hb : Booted pin w e b) (p : Cursor w e sig b t regs start h i x)
    (fr : Frame (CallerByte w) x.cpu.external y.cpu.external)
    (stop : Queue.CallerSpan w e sig j y k z) (ready : NicBar.Ready w e z)
    (stack : z.cpu.GPR[4] = 0x123fe90) (ip : z.cpu.RIP = 0x208ed0) :
    Failed w e sig b t regs k z := by
  have f := fixed fr
  obtain ⟨trail,hist⟩ := p.trail.advance hb p.caller.tx p.caller.mac q.path q.quietTx q.events f
  have reply := p.caller.report.read (q.path.map fun _ _ _ _ _ u => u.1) q.call.ready f
  have last := stop.history hb hist.tx hist.mac
  have log := stop.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩
  have total : Frame (CallerByte w) x.cpu.external z.cpu.external := by
    apply fr.trans
    apply stop.frame.mono
    rintro a ⟨⟨stable,_⟩,stack',_⟩
    refine ⟨stable,?_⟩
    unfold Window at stack' ⊢
    omega
  obtain ⟨saved,_,off⟩ := outer total hb.1 p.caller.saved p.caller.counters p.caller.off
  refine ⟨trail.pre.read hb log,trail.tables.trans (stop.fixed.mono fun _ => Gdt.fixed hb.1),
    stop.report reply ready,p.caller.files.nic hb.1 (fixed total),
    stop.fields.ready (q.call.strings.ready p.caller.strings),last.tx,last.mac,
    ready,off,saved,stack,ip,?_⟩
  rw [stop.tail hb.1,q.call.tail,BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le _ _) (by have := q.watch.hi; omega)

theorem Returned.reject (q : Returned w e sig sp ptr dst ret h i x j y)
    (hb : Booted pin w e b) (p : Cursor w e sig b t regs start h i x)
    (fr : Frame (CallerByte w) x.cpu.external y.cpu.external)
    (test : Features.Tested w e sig r 0x209c19 j y k z) :
    Resume.Plan e sig (Assembly.Tick w e sig b) k z (Failed w e sig b t regs) := by
  apply ((test.reject hb.2.1).plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicGuarded u.1)).weaken
  intro l d down
  exact q.failure hb p fr ⟨test.strings.trans down.fields,test.path.trans down.path,
    (test.stable.trans down.frame).mono fun _ hp => hp.1⟩ down.ready down.sp down.pc

end Kernel.Proofs.Direct.NicExec.Admin
