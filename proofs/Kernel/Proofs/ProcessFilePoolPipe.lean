import Kernel.Proofs.ProcessFilePoolPipeBody
import Kernel.Proofs.ProcessFilePoolPipeTransfer
import Kernel.Proofs.ProcessFilePoolFresh
import Kernel.Proofs.ProcessFilePoolRouted
import Kernel.Proofs.ProcessOutsidePipe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

theorem pipeRow (schedule : AnswerSchedule) : Row (fun r => r = 27) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t entry call nr cov part _ fd desc u held
  obtain ⟨l,jl,hl,before,k,a,pre,ent,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ :=
    entered (num := 27) entry call nr (by decide) part
  change (regRax (traceWith e sig b j).cpu).toNat = 27 at nr
  let h := traceWith e sig b l
  have hw := rd.world
  have fr : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have res := entry.src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 steps
  have boot : Frame BootPT.area a.cpu.external h.cpu.external :=
    fr.mono fun _ hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SlotModel.SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ctx : Pipe2Ctx w e i a h x := by
    refine ⟨hw,call.env,rd,kc,io,dma,ent.selected.image,boot,?_,hm,mt,hd.pc,sp,?_,
      (hd.keep 7 (by decide) (by decide)).trans fresh.proc⟩
    · intro zero v act
      change c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b l).cpu.CR3 = some v at act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    have wd := hd.word
    rw [sp] at wd
    exact wd
  have tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    fr.mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
      SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  let used := SlotModel.FsRecovery.Close.UsedAt a.cpu.external
  obtain ⟨_,plan⟩ :=
    Pipe.pipe2Body
      (U := used) (b := b) (l := l) (sig := sig) ctx tabA (fun _ hp => hp)
  obtain ⟨r,c,lo,hi,body,actual,d⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.1) rfl (cov.mono hl) hl part.user
  subst c
  have ticks := (body.traced rfl (cov.mono hl)).2.2
  have after : Keeps (traceWith e sig b) l r :=
    Pipe.keeps fun q low high => (ticks q low high).2
  have keep : Frame (FreshKeepW i) a.cpu.external (traceWith e sig b r).cpu.external :=
    (fr.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (d.keep.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have tab : FsRun.SameChannels a.cpu.external (traceWith e sig b r).cpu.external ∨
      SlotModel.FsRun.Pipe2.Made i a.cpu.external (traceWith e sig b r).cpu.external := by
    rcases d.tab with same | made
    · exact .inl ((FsRun.TableBytes.channels tabA).trans same)
    exact .inr (made.back tabA)
  have path : Span e sig (Pipe2Tick used w e sig b) k a r (traceWith e sig b r) :=
    (hist.map fun _ _ _ _ _ s => Or.inl (Or.inr (Or.inl s))).trans d.seg.body
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    res.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rtH : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields tabA fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have rtR := d.files rtH
  have chan := pipe2ChannelsAt entry.src call pre ent path (fun _ _ hp => hp) keep rtA rtR tab
  have fixed := pipe2FixedAt entry.src call pre ent path (fun _ _ hp => hp) rtA rtR tab (BitVec.eq_of_toNat_eq nr)
  have rp := finishAtW entry.src call pre ent hist rd kp dk fresh hd mt (d.endAt mt) chan fixed
  have ne : l ≠ r := by
    intro eq
    have first : (view (traceWith e sig b l)).pc = 0x202cc0 := mt.pc.trans ctx.pc
    rw [eq,rp.reply.pc] at first
    contradiction
  have tail : Keeps (traceWith e sig b) r t :=
    nonblocking schedule entry call rp (Pipe2Rax.notBlock d.rax) (by omega) hi cov part
  exact before.trans (after.trans tail (by omega)) jl held

end Kernel.Proofs.Direct.ProcessFilePool
