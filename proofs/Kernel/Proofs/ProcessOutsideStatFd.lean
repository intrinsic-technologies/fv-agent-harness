import Kernel.Proofs.ProcessOutsideStatCert
import Kernel.Proofs.ProcessOutsideStatFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Stat
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (HistKept SegEnd)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
set_option pp.structureInstances false

open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open SlotModel.FsRun
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {i : Fin 16} {l k j n : Nat} {ip : Addr}
    {rs : Direct.ProcessRun.Regs} {m : Ram} {f : BitVec 16} {x y : View}

theorem inspect (kind : FstatKind rs m f (view c)) (valid : Fcntl.Valid f)
    (proc : rs[7] = Direct.ProcessRun.entryAddr i)
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e c) (kc : KernelState c) :
    ∃ cost, Resume.PlanCost e sig Step cost k c (fun t d =>
      SegEnd w e sig b k c t d ∧ FstatBuffer rs m (view d)) := by
  rcases kind.pc with pipe | inode
  · have pack := (Cert.FstatKind.pipe kind pipe proc).bind (k := 4)
      (R := FstatBuffer rs m) fun _ h => Cert.FstatBuilt.call h
    refine ⟨5+4,(follow (k := k) (b := b) handler rd kc pack).weaken ?_⟩
    rintro t d ⟨_,seg,z,buf,mt⟩
    exact ⟨seg,buf.transfer mt⟩
  let idx := (memLoad (view c).ram (ofilePointer f + 8) 32).toNat
  have fields : Save.Safe.Proof (3+14) (view c) (FstatMode rs m idx) :=
    (Cert.FstatKind.inode kind inode valid).bind (k := 14) fun _ h =>
      Cert.FstatInode.fields h kind.bound
  have first := follow (k := k) (b := b) handler rd kc fields
  suffices ∃ len, Resume.PlanCost e sig Step (17+len) k c (fun t d =>
      SegEnd w e sig b k c t d ∧ FstatBuffer rs m (view d)) by
    obtain ⟨len,path⟩ := this
    exact ⟨17+len,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t d ⟨_,seg,z,mode,mt⟩
  obtain ⟨len,build⟩ := Cert.FstatMode.built (mode.transfer mt) kind.bound
  have pack := build.bind (k := 4) (R := FstatBuffer rs m) fun _ h => Cert.FstatBuilt.call h
  refine ⟨len+4,(follow (k := t) (b := b) handler seg.ready seg.kernel pack).weaken ?_⟩
  rintro u g ⟨_,last,v,buf,rel⟩
  exact ⟨seg.trans last,buf.transfer rel⟩

theorem prepare (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x202c00) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    Resume.PlanCost e sig Step (26 + (Direct.Fill.cost 32 + 4)) l h
      (FstatTested w e sig b i l h) := by
  have first := follow (b := b) (k := l) handler fd.ctx.ready.toReady kc (Cert.FdContext.fill fd pc)
  apply first.bind
  rintro k c ⟨_,seg,x,xfill,mt⟩
  have fill := xfill.transfer mt
  have ctx := fd.ctx.after seg (fstatFrame fill.frame)
  have run := bulk (k := k) (b := b) handler ctx.ready seg.kernel
    (filesRestricted seg ctx.ready.world hm) (fd.root.after seg.kept) (fillTrack fill w i).toC
  apply run.bind
  rintro t d ⟨memset,y,post,md⟩
  have clear := fill.cleared post md
  have bound := clear.object fd.tables fd.small fd.slot
  have cert := Cert.FstatCleared.kind clear fd.slot bound
  refine (follow (k := t) (b := b) handler memset.ready memset.kernel cert).weaken ?_
  rintro u g ⟨_,last,z,kind,matchZ⟩
  exact ⟨(seg.trans memset).trans last,kind.transfer fd.slot matchZ⟩

theorem copyFd (fd : FdContext w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b l h k c)
    (buf : FstatBuffer (view h).regs (view h).ram (view c)) :
    ∃ cost, Resume.PlanCost e sig Step cost k c (StatEnd w e sig b l h) := by
  have ctx := fd.ctx.after seg (fstatFrame buf.2)
  obtain ⟨len,track⟩ := copyTrack buf.1 fd.proc ctx (by decide)
  have copy := bulk (k := k) (b := b) handler ctx.ready seg.kernel
    (filesRestricted seg ctx.ready.world hm) (fd.root.after seg.kept) track
  refine ⟨len+1+6,copy.bind ?_⟩
  rintro t d ⟨middle,y,res,mt⟩
  have back := buf.1.copied (.refl _) res mt.mem mt.pc mt.regs
  have saved := (fstatSaves (view h).regs (view h).ram fd.ret).frame buf.2
  have ep := Cert.Copied32.finishFstat back saved
  refine (follow (k := t) (b := b) handler middle.ready middle.kernel ep).weaken ?_
  rintro u g ⟨_,last,z,out,rel⟩
  exact out.endAt rel ((seg.trans middle).trans last) (fstatFrame (buf.2.trans back.frame))
    back.nonblocking

theorem finishFd (test : FstatTested w e sig b i l h k c) (fd : FdContext w e i h)
    (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig Step cost k c (StatEnd w e sig b l h) := by
  obtain ⟨len,path⟩ := inspect (b := b) (k := k) test.2 fd.slot fd.proc handler
    test.1.ready test.1.kernel
  obtain ⟨tail,full⟩ := RunGuardCold.Cost.bindVariable path (S := StatEnd w e sig b l h)
    fun out => copyFd fd handler hm (test.1.trans out.1) out.2
  exact ⟨len+tail,full⟩

theorem spilled {r : Addr} {len : Nat} (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (nb : r ≠ KernelObjects.Dispatch.kBlock)
    (run : Save.Safe.Proof len (view h) (Spilled (view h).regs (view h).ram r)) :
    Resume.PlanCost e sig Step len l h (StatEnd w e sig b l h) := by
  apply (follow (k := l) (b := b) handler rd kc run).weaken
  rintro t d ⟨_,seg,z,out,mt⟩
  have ret : StatReturn (view h).regs z.ram r z :=
    ⟨out.pc,out.sp,out.bx,out.stride,out.value,rfl⟩
  exact ret.endAt mt seg (out.frame.mono fun _ hp => hp.2) nb

theorem descriptor
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 7 0x200cae x)
    (mt : Matches x (view h)) (rd : SlotModel.Ready w e h)
    (kc : KernelState h) (kp : SlotModel.Kept a h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Step cost l h (StatEnd w e sig b l h) := by
  have handler : KernelHandler w e sig := kernelHandler call.env
  have pc : (view h).pc = 0x202c00 := mt.pc.trans hd.pc
  by_cases bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j i
  · have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
    have word := hd.word
    rw [sp] at word
    have sp' : (view h).regs[4] = 0x123ff18 := by rw [mt.regs,sp]
    have ret : memLoad (view h).ram 0x123ff18 64 = 0x200cae :=
      (mt.mem.load (by direct_bounds)).trans word
    have fd : (view h).regs[6] = regRdi (traceWith e sig b j).cpu := by
      rw [mt.regs]
      have arg : x.regs[6] = SysTransition.saved y 0x248 := (hd.args 0).2.1
      exact arg.trans (fresh.user _ ent.origin.regs).2.1
    rcases bad with big | ⟨small,invalid⟩
    · refine ⟨20,by decide,spilled (r := 0xfffffffffffffff7) handler rd kc (by decide) ?_⟩
      apply AvoidCert.atPc pc
      exact Cert.FstatVisit.Framed.fstatAbove _ _ _ sp' ret (by rw [fd]; exact big)
    have proc : (view h).regs[7] = Direct.ProcessRun.entryAddr i := by
      rw [mt.regs]
      exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc
    refine ⟨24,by decide,spilled (r := 0xfffffffffffffff7) handler rd kc (by decide) ?_⟩
    apply AvoidCert.atPc pc
    apply Cert.FstatVisit.Framed.fstatSlot _ _ _ i proc sp' ret (by rw [fd]; exact small)
    rw [fd]
    have area := slot_inputs i _ small
    have out := slot_outside i _ small
    have eq : Fcntl.file (view h).ram i (regRdi (traceWith e sig b j).cpu) =
        Fcntl.file (view a).ram i (regRdi (traceWith e sig b j).cpu) := by
      exact (mt.mem.load area).trans (by rw [hd.mem]; exact fresh.afterPush.frame.load out)
    rw [eq]
    exact slotBad ent small invalid
  have fd := fdContext src call pre ent hist fresh hd mt rd kp bad
  have first := prepare (b := b) (l := l) fd handler pc kc hm
  obtain ⟨tail,full⟩ := RunGuardCold.Cost.bindVariable first (S := StatEnd w e sig b l h)
    fun out => finishFd out fd handler hm
  exact ⟨26+(Direct.Fill.cost 32+4)+tail,by omega,full⟩

end Kernel.Proofs.Direct.ProcessOutside.Stat
