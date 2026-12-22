import Kernel.Proofs.FlowCertTransportEarlySubmitClock
import Kernel.Proofs.HighCopyAdminStore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin NicAdmin.Submit
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicAdmin.Submit.Reply
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.Reply.setup
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.Reply.pointer

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc s dst a ret p : Addr} {h n i j k : Nat} {cmd : ByteArray}
  {r : BitVec 5} {disp : BitVec 32} {code : List UInt8} {d : Disp}
  {src : BitVec 3} {offset : BitVec 8}

theorem replyRead (site : LoadSite pc (load code 8 64 r (address disp)))
    (no : OutsideEntry pc)
    (delta : disp.signExtend 64 = 0x1000 + bump n) (bound : n+8 ≤ 64)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ans : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (ip : x.cpu.RIP = pc) (hh : h < 13) (ax : x.cpu.GPR[0] = bump (h*64))
    (di : x.cpu.GPR[7] = 0x1601000) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 1 i x
      (fun _ => Reply.Read w e h n r (pc+8) x) := by
  have addr := acqAddress hh ax di delta
  have guard : Inside FlowCert.Dma ((view x).ea (address disp) 8) 8 := by
    rw [addr]
    exact (DmaRun.acq_inside h n 8 bound).mono DmaRun.acq_dma
  have path := loadPlan (sig := sig) (i := i) site he ready.toReady ready.dmaBacked ip guard no
  exact (path.map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr chk.logged.1))).weaken fun out =>
      readResult ready ans poll out addr bound

theorem replyOrdinary {Q : View → Prop} (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (ans : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (cert : DirGuard n (view x) Q)
    (tables : ∀ y, Q y → Frame BootPT.area x.cpu.external y.ram) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) n i x (fun _ y =>
      Reply.Step w e h x y ∧ ∃ a, Q a ∧ Matches a (view y) ∧
        Frame (Resume.StableByte w) a.ram y.cpu.external) := by
  have path := guarded (sig := sig) (i := i) he ready.toReady cert.direction
  apply ((pcHistory path).map (Q := Kept (PollEdge w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inl chk.logged.1))).weaken
  rintro j y ⟨steps,_,strings,live,a,out,mt,fr⟩
  have quiet := steps.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1.1
  have post := ready_quiet ready live quiet ((tables a out).trans
    (fr.mono fun _ hp => Inputs.stable ready.cpu.world (Direct.Inputs.tables hp)))
  have span := pollSpan (w := w) ready.dma (steps.map fun _ _ _ _ _ g => .inl g.1)
  have after := ans.through ready.dma span poll
  exact ⟨⟨post,strings,after.1,after.2,(poll.through ready.dma span).2⟩,a,out,mt,fr⟩

theorem replyStore {src : BitVec 3}
    (site : Direct.Site pc (Form.store64 0x48 src (.base 6 d)))
    (no : (pc == 0x202310) = false) (other : (pc == 0x205b90) = false)
    (delta : d.value = bump n)
    (bound : n+8 ≤ 64) (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ans : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external) (ip : x.cpu.RIP = pc)
    (buf : Reply.Buffer dst) (si : x.cpu.GPR[6] = dst)
    (value : (view x).reg (Form.operandReg 0x48 src) = word h n x) :
    Resume.PlanCost e sig (Kept (PollEdge w e sig)) 1 i x
      (fun _ => Written w e dst h n (pc+bump (3+(AddrMode.base 6 d).tail.length)) x) := by
  have high := buf.hi
  have low := buf.lo
  change (view x).regs[6] = dst at si
  have pos : (dst+bump n).toNat = dst.toNat+n := addr_sum _ _ (by omega)
  have cert : DirGuard 1 (view x) (fun y =>
      y.pc = pc+bump (3+(AddrMode.base 6 d).tail.length) ∧ y.regs = x.cpu.GPR ∧
      y.ram = memStore x.cpu.external (dst+bump n) (word h n x)) := by
    refine .issue (dirStamp _ _ _ site no (fun _ _ => rfl) other) ip ?_
      (fun _ => ?_) (fun _ => .done ⟨?_,rfl,?_⟩)
    · change Inside Workspace ((view x).regs[6]+d.value) 8
      rw [si,delta]
      exact buf.inside.sub n 8 bound
    · change Journal (Write.store ((view x).regs[6]+d.value)
        ((view x).reg (Form.operandReg 0x48 src))).journal
      rw [si,delta]
      apply Journal.store <;> (first | unfold Separate | unfold BudgetSep)
      all_goals
        simp only [BitVec.reduceToNat,pos] <;> omega
    · exact congrArg (fun p : Addr => p+bump (3+(AddrMode.base 6 d).tail.length)) ip
    · change memStore x.cpu.external ((view x).regs[6]+d.value)
        ((view x).reg (Form.operandReg 0x48 src)) = _
      rw [si,delta,value]
  refine (replyOrdinary he ready ans poll cert ?_).weaken ?_
  · rintro a ⟨_,_,ram⟩
    rw [ram]
    apply untouched buf bound
    intro p hp
    unfold BootPT.area at hp
    unfold Window
    omega
  · rintro j y ⟨step,a,⟨rip,regs,ram⟩,mt,fr⟩
    rw [ram] at fr
    exact storeResult ready step (mt.pc.trans rip) (mt.regs.trans regs) buf bound fr

end Kernel.Proofs.Direct.NetRun.Early
