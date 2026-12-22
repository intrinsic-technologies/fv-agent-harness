import Kernel.Proofs.ProcessFileRegularDispatch
import Kernel.Proofs.ProcessSwitchStat
import Kernel.Proofs.PrepMapSeekEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.RunGuardCold.Fresh
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  (AllowedEntry ResolveInputs resolveInputs allowedEntry)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (copiedAt GetcwdCopied lenNat)
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem cwdRecords (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : Ready w e h) (kc : KernelState h) (kp : Kept a h)
    (hm : restricted w h.cpu.external) (fresh : SysTransition.Fresh i (view a) y)
    (hd : SysTransition.Handler y 17 0x200cae x) (mt : Matches x (view h)) :
    ∃ m, Resume.PlanCost e sig (BodyTick w e sig b i) m l h (fun t c =>
      SegEnd w e sig b l h t c ∧ Back (view h) (view c)) := by
  have info (cap : memLoad (view h).ram (fieldAddr i 708) 32 ≠ 0) :
      AllowedEntry i (view h) ∧ ResolveInputs w e i h := by
    have inp := ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
    have eq : memLoad (view h).ram (fieldAddr i 708) 32 =
        (Direct.ProcessRun.field (traceWith e sig b j) i Direct.ProcessRun.lm.procFsCapOff).toBitVec := by
      rw [mt.mem.load (n := 32) inp,hd.mem,fresh.afterPush.frame.load (n := 32)
        (ProcessRun.call_outside_field i (off := 708) (by decide) (by decide))]
      exact (ent.frame.load inp).trans (Direct.ProcessRun.field_load _ i (off := 708) (by decide))
    have allow := allowedEntry src ent fresh hd mt (fun z => cap (eq.trans (congrArg UInt32.toBitVec z)))
    exact ⟨allow,resolveInputs src call pre ent hist fresh hd mt allow (.zero _ _) (.refl _) rd⟩
  have pc : (view h).pc = 0x204e80 := mt.pc.trans hd.pc
  have proc : (view h).regs[7] = entryAddr i := by
    rw [mt.regs]
    exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ret := hd.word
  rw [sp] at ret
  obtain ⟨_,walk⟩ := walkFilter (sig := sig) (l := l) b call.env rd kc pc proc (by rw [mt.regs,sp])
    ((mt.mem.load (by direct_bounds)).trans ret) (fun cap => ⟨(info cap).1,(info cap).2.parents⟩)
  refine (RunGuardCold.Cost.bindVariable walk (S := fun t c =>
    SegEnd w e sig b l h t c ∧ Back (view h) (view c)) ?_).elim fun _ p => ⟨_,p⟩
  rintro t c ⟨seg,_,stage⟩
  rcases stage with done | ⟨cap,fr,np,copy⟩
  · exact ⟨0,.here ⟨seg,done⟩⟩
  have hm' := seg.body.fold (fun _ z => restricted w z.cpu.external) hm
    fun _ _ _ _ prev _ hit => prev.frame ((hit.park rd.world).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  have mem := KernelChecked.memory (hist.map fun _ _ _ _ _ s => s.1.kernel)
    ent.selected.ready rd kp ent.selected.memory
  obtain ⟨allowed,inputs⟩ := info cap
  obtain ⟨m,path⟩ := copySegment (k := t) (sig := sig) b call.env (copyContext inputs.context seg fr)
    seg.kernel allowed.slot hm' (seg.memory mem).trap copy proc
  refine ⟨m+(3+8),path.bind ?_⟩
  rintro u d ⟨second,z,rz,memz,pcz,regsz⟩
  let z' : View := ⟨z.pc,z.regs,(view d).flags,z.ram⟩
  have cp := copiedAt copy rz
  have cp' : GetcwdCopied (view h).regs (0x100 - np) z.regs[0] z' :=
    ⟨cp.pc,cp.sp,cp.value,cp.len,cp.saves⟩
  have mtz : Matches z' (view d) := ⟨pcz,regsz,rfl,memz⟩
  have keep : Frame KeepRec (view h).ram z'.ram := fr.trans (rz.frame.mono fun _ hq => copyKeep hq)
  refine (follow (k := u) b i call.env second.ready second.kernel (Framed.getcwdCopiedReturn cp') mtz).weaken ?_
  rintro v f ⟨third,zf,⟨_,ans,unwind⟩,matchF⟩
  refine ⟨(seg.trans second).trans third, (fromUnwind (x := view h) unwind ?_ ?_).transfer matchF⟩
  · rw [ans.ram]
    exact keep
  rw [ans.value]
  exact copyAnswerRax _ _ (by rw [lenNat np copy.bound]; omega)

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte onReads)
open SlotModel.VisitGetcwd (cwdRecords Back BodyTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem getcwdRow {P : Ram → Prop} (frame : ∀ {m n}, Frame ReadByte m n → P m → P n)
    (scalar : ScalarRow P) : CallRow P (fun nr => nr = 17) := by
  intro w e sig b j i n ip l ent call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 17 := BitVec.eq_of_toNat_eq num
  have visit := ProcessSwitch.handlerEntry ent
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan visit call (cost := 185)
    (fun o => SlotModel.VisitGetcwd.Framed.routedGetcwd o nr)
  obtain ⟨u,h,lo,hi,_,atH,_,hm,k,a,pre,src,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    ProcessSwitch.byUser front (fun s => s.priv) rfl ent.here.covered next.order next.user
  rw [num] at hd
  obtain ⟨_,body⟩ := cwdRecords visit.src call pre src hist rd kc kp hm fresh hd mt
  obtain ⟨t,c,ut,tl,_,atC,seg,out⟩ := ProcessSwitch.byUser body
    (fun s => (BodyTick.quiet ent.here.boot.1 s).priv) atH (cov.mono hi) hi next.user
  obtain ⟨en,value⟩ := Back.finish seg out
  have rp := RunGuardCold.Fresh.finishAt visit.src call pre src hist rd kp dk fresh hd mt en
  have keep : Frame ReadByte (traceWith e sig b j).cpu.external c.cpu.external := by
    refine (src.frame.mono fun _ hp => ReadByte.input hp).trans ?_
    refine ((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => onReads i hp).trans ?_
    apply out.keep.mono
    rintro p (tab | row)
    · exact .inr tab.records
    exact .inr ⟨by omega,by omega⟩
  subst c
  exact scalar ent call cov next tl rp value.nonblocking (by omega) (frame keep old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
