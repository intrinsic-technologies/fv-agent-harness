import Kernel.Proofs.ProcessFileBlocksPipe
import Kernel.Proofs.ProcessFilesOpenEffectRow
import Kernel.Proofs.ProcessSwitchOpen

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh
open SlotModel.VisitDescriptor (routedDesc)
open SlotModel.SysSeek (ReadByte onReads)
open ProcessSwitch (handlerEntry byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem pipe2Account {P : Ram → Prop} (frame : Framed P)
    (install : ∀ {i m n}, PipeEdit i m n → P m → P n)
    (reply : ReplyFrame P) (answer : AfterAnswer P) : CallRow P (fun r => r = 27) := by
  intro w e sig b j i n ip last original call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 27 := BitVec.eq_of_toNat_eq num
  have entry := handlerEntry original
  have src := entry.src
  have hw : valid w := entry.here.boot.1
  have he := call.env
  obtain ⟨_,plan1⟩ := VisitRead.entryPlan (cost := 183) entry call
    fun o => routedDesc o (.inl nr)
  obtain ⟨l,h,lo,hi,span1,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd0,mt⟩ :=
    byUser plan1 (fun s => s.priv) rfl entry.here.covered next.order next.user
  have hd : SlotModel.SysTransition.Handler y 27 0x200cae x := by
    rw [nr] at hd0
    exact hd0
  have cut := entry.cut span1
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have bootAH : Frame BootPT.area a.cpu.external h.cpu.external :=
    frAH.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SlotModel.SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ctx : Pipe2Ctx w e i a h x := by
    refine ⟨hw,he,rd,kc,ioH,dmaH,ent.selected.image,bootAH,?_,
      hm,mt,hd.pc,sp,?_,
      (hd.keep 7 (by decide) (by decide)).trans fresh.proc⟩
    · intro zero v act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    · have wd := hd.word
      rw [sp] at wd
      exact wd
  have tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    frAH.mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
      Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  have pipeJ (r : Nat) (small : r < 4) :
      ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) =
        ramReadU32 (traceWith e sig b j).cpu.external (Transport.pipeAddr FsRun.lm r) := by
    have area := FsRun.TableBytes.pipe ⟨r,by omega⟩
    exact LoaderSpan.word32 ent.frame _
      (fun t ht => FsRun.Records.input (FsRun.TableBytes.records (area.byte t (by omega))))
  have hU : ∀ r, Pipe2Used e sig b j r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r := by
    intro r hr
    unfold SlotModel.FsRecovery.Close.UsedAt
    rw [pipeJ r.val r.isLt]
    exact hr
  have hU' : ∀ r (small : r < 4), ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) = 1 →
      Pipe2Used e sig b j ⟨r,small⟩ := by
    intro r small hr
    unfold Pipe2Used SlotModel.FsRecovery.Close.UsedAt
    rw [← pipeJ r small]
    exact hr
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have sameAH : FsRun.SameChannels a.cpu.external h.cpu.external := FsRun.TableBytes.channels tabA
  obtain ⟨mb,planb⟩ := pipe2BodyEdit (U := Pipe2Used e sig b j) (b := b)
    (l := l) (sig := sig) ctx tabA hU
  obtain ⟨t,c,mid,upper,body,atC,d,edit⟩ := byUser planb
    (fun s => (s.wide.lite hw).2.2.2.priv) atH cut.covered hi next.user
  have keepAC : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (d.keep.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have tab : FsRun.SameChannels a.cpu.external c.cpu.external ∨
      SlotModel.FsRun.Pipe2.Made i a.cpu.external c.cpu.external := by
    rcases d.tab with same | made
    · exact .inl (sameAH.trans same)
    · exact .inr (made.back tabA)
  have path2 : Span e sig (Pipe2Tick (Pipe2Used e sig b j) w e sig b) k a t c :=
    (hist.map fun _ _ _ _ _ s => Or.inl (Or.inr (Or.inl s))).trans
      body
  have chan := pipe2ChannelsAt src call pre ent path2 hU' keepAC rtA (d.files rth) tab
  have fixed := pipe2FixedAt src call pre ent path2 hU' rtA (d.files rth) tab
  have rp := finishAtW src call pre ent hist rd kp dk fresh hd mt (d.endAt mt) chan
    (by first | exact fixed | exact fixed nr)
  have front := frame (ent.frame.mono fun _ hp => FsRun.Records.input hp) old
  have out := install edit (reply (i := i) frAH front)
  have nb := Pipe2Rax.notBlock d.rax
  subst c
  exact wide reply answer original call cov next upper rp nb (by omega) out

theorem pipe2Row {P : Ram → Prop}
    (frame : ∀ {m n}, Frame ReadByte m n → P m → P n)
    (install : ∀ {i m n}, PipeEdit i m n → P m → P n)
    (reply : ReplyFrame P) (answer : AfterAnswer P) : CallRow P (fun r => r = 27) := by
  refine pipe2Account ?_ install reply answer
  intro m n fr old
  refine frame (fr.mono ?_) old
  rintro p (tab | row)
  · exact tab.records
  exact ⟨by omega,by omega⟩

theorem pipe2Metadata {P : Ram → Prop}
    (frame : ∀ {m n}, Frame FsRun.Metadata m n → P m → P n)
    (answer : AfterAnswer P) : CallRow P (fun r => r = 27) := by
  refine pipe2Row ?_ ?_ ?_ answer
  · exact fun fr old => frame (fr.mono fun _ hp => .inl (.inl hp)) old
  · exact fun edit old => frame edit.metadata old
  · intro i m n fr old
    exact frame (fr.mono fun _ hp => onReads i (.inl (.inl hp))) old

end Kernel.Proofs.Direct.ProcessFiles.Regular
