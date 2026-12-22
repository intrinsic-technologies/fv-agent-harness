import Kernel.Proofs.ConsoleReadyPoll
import Kernel.Proofs.ConsoleRunReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b : PlatformState} {i entry k : Nat} {up : Bool}
  {report : List Uart.Write} {bytes : List UInt8}

private theorem Tx.firstWrite (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (uart : ∀ t, e.uartStatus t = 0x60) (built : Tx.Built bytes (view b))
    (cur : Cursor Kernel.Proofs.selectedDestination w e (traceWith e sig b₀) (obsWith e sig b₀)
      entry i report (setupLog ++ Tx.writes bytes)) :
    Resume.Plan e sig (ReportStep Kernel.Proofs.selectedDestination w e sig b₀) i b
      (fun j _ => Writes (obsWith e sig b₀) j ≠ []) := by
  apply (Wait.testSetupReadyPlan (dest := Kernel.Proofs.selectedDestination) he pos uart built.pc built.sp).bind
  rintro j a ⟨waited,proceed,ready⟩
  have cert := Tx.arm proceed (built.lens.waited waited)
  have plan := waited.pos.follow (dest := Kernel.Proofs.selectedDestination) he cert (by
    rintro y ⟨_,_,_,ram⟩
    rw [ram]
    exact Frame.refl _)
  apply plan.plan.bind
  intro l c mid
  obtain ⟨y,⟨tx,armed,_,_⟩,mt,_⟩ := mid.final
  have ip : c.cpu.RIP = 0x20a405 := mt.pc.trans tx
  have base : (view c).regs[13] = 0xea600003 := by rw [mt.regs,armed.port]
  have site : (Op.setup 0xea600003 3).At (input e c) :=
    ⟨show Setup c.cpu.RIP 0xea600003 3 from ip.symm ▸ Setup.line,base⟩
  have cursor := (waited.cursor cur).through mid.le mid.silent
  have write := emit (u := ⟨3,3,false⟩) he mid.pos site cursor rfl
    (.inl ⟨rfl,fun _ => mid.ready ready⟩)
  exact (write.plan.map (Q := ReportStep Kernel.Proofs.selectedDestination w e sig b₀)
    (fun _ _ _ _ _ access => Or.inr access)).weaken fun out => out.nonempty

theorem Report.firstWrite (he : EnvValid c6iMetalLayout e) (uart : ∀ t, e.uartStatus t = 0x60)
    (pos : Position w e sig b₀ i b) (pc : (view b).pc = 0x20a130)
    (sp : (view b).regs[4] = 0x123fe88) (ret : memLoad b.cpu.external 0x123fe88 64 = 0x208f12)
    (status : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i up)
    (bound : (ramReadU16 b.cpu.external KernelLinkMap.pinned.adminCountAddr).toNat ≤ 11)
    (hist : MacLog.At w e sig b₀ i) (empty : Writes (obsWith e sig b₀) i = []) :
    Resume.Plan e sig (Report.Check Kernel.Proofs.selectedDestination w e sig b₀) i b
      (fun j _ => Writes (obsWith e sig b₀) j ≠ []) := by
  obtain ⟨hv,hyper⟩ := Hypervisor.ofValid he
  have cur := Report.startCursor pos pc status rfl bound hyper empty
  have data := Report.Fields.entry pos.atIndex status.published hist
  apply (Report.beginPlan (dest := Kernel.Proofs.selectedDestination) he pos pc sp ret hyper).plan.bind
  intro j a q
  have now := data.frame (q.frame.mono (Report.fieldsStable pos.ready.cpu.world))
  have cert := Report.render q.pc q.ax ⟨q.sp,q.bp,q.bx⟩ q.pos.ready.cpu.code now q.buf
  have start := q.pos.build (dest := Kernel.Proofs.selectedDestination) he cert
    (fun _ built => built.piece.protectedFrame.mono Report.Protected.bus)
  apply start.plan.bind
  intro l c post
  obtain ⟨y,built,mt,fr⟩ := post.final
  have cursor := (cur.through q.le q.silent).through post.le post.silent
  have rendered := Report.built_after built mt q.pos.ready.cpu.world fr
  exact (Tx.firstWrite he post.pos uart rendered cursor).map fun _ _ _ _ _ step => Or.inl step

end Kernel.Proofs.Direct.Console
