import Kernel.Proofs.ProcessFilesListAt
import Kernel.Proofs.ProcessFilesReadValue
import Kernel.Proofs.KernelObjects.Ramfs.Stores

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open SlotModel.FsRun.FamilyFiles
open SlotModel.DwordCompare.Write (position)
open SlotModel.SysSeek (ReadByte rowRead)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n r : Ram} {x : View} {v : BitVec 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem reads (fr : Frame dentsKeep m n) : Frame ReadByte m n := by
  apply fr.mono
  intro p hp
  refine ⟨ReadByte.input hp,?_⟩
  rcases hp with table | row
  · exact (DentsProtected.before (.inr table)).2
  · unfold Scratch Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Change.ofRead (fr : Frame ReadByte m n) : Change m n :=
  ⟨fr.mono fun _ hp => .inl hp,fun k _ => rowRead fr k 16 64 (by decide)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Change.before (ch : Change n r) (fr : Frame ReadByte m n) : Change m r := by
  refine ⟨(fr.mono fun _ hp => .inl hp).trans ch.tables,?_⟩
  intro k reg
  have kind : ofKind n k.val = ofKind m k.val := rowRead fr k 4 32 (by decide)
  exact (ch.regular k (kind.trans reg)).trans (rowRead fr k 16 64 (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem directoryChange (fr : Frame dentsKeep m x.ram) (valid : SlotModel.FsRun.Fcntl.Valid v)
    (dir : memLoad m (ofilePointer v + 4) 32 = 2)
    (ram : n = memStore x.ram (ofilePointer v + 16) x.regs[12] ∨ n = x.ram)
    (endAt : Frame Inputs n r) (fields : Frame FsRun.TableBytes m r) : Change m r := by
  have after : Frame ReadByte n r := endAt.mono fun _ hp => ReadByte.input hp
  refine ⟨fields,?_⟩
  intro o reg
  have first : position x.ram o = position m o := rowRead (reads fr) o 16 64 (by decide)
  have last : position r o = position n o := rowRead after o 16 64 (by decide)
  rw [last,← first]
  rcases ram with eq | eq
  · have ne : o.val ≠ v.toNat-1 := by
      intro hit
      have same : ofileAddr o.val = ofilePointer v := by
        apply BitVec.eq_of_toNat_eq
        rw [ofileAddr_toNat o.isLt,ofile_nat v valid,hit]
      rw [ofKind,same,dir] at reg
      exact (by decide : (2#32) ≠ 1) reg
    have bound := ofileAddr_toNat o.isLt
    have pos : (ofileAddr o.val + 16).toNat = (ofileAddr o.val).toNat + 16 :=
      addr_sum _ 16 (by omega)
    have ptr := ofile16Nat valid
    have hi := valid.2
    rw [eq,position,position]
    apply read_past
    unfold Separate
    omega
  · rw [eq]

end Kernel.Proofs.Direct.ProcessFiles.Listing

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.FsRun (TableBytes)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Direct.LoaderBoundary (AvoidCert)
open Direct.ProcessFiles.Listing (Change reads directoryChange)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a : PlatformState} {k j l : Nat} {rs : Direct.ProcessRun.Regs}
    {m : Ram} {n : BitVec 16} {x : View}

def ListEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun t c => EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
    Change h.cpu.external c.cpu.external

def ListWrite (x : View) (n : BitVec 16) (j : Nat) (v : Addr) (r : Ram) : Prop :=
  (x.regs[0] = 0 ∧ v = BitVec.ofNat 64 (72*j) ∧
    r = memStore x.ram (ofilePointer n + 16) x.regs[12]) ∨
  (v.toInt < 0 ∧ r = x.ram)

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsCopied.listFinish (a : DentsCopied rs m n j x) (bound : j ≤ 56) (valid : Fcntl.Valid n) :
    ∃ cost r data, r ≠ KernelObjects.Dispatch.kBlock ∧ ListWrite x n j r data ∧
      DentsCert cost x (StatReturn rs data r) := by
  have saved := a.base.saved
  by_cases ok : x.regs[0] = 0
  · refine ⟨15,BitVec.ofNat 64 (72*j),memStore x.ram (ofilePointer n + 16) x.regs[12],
      ?_,?_,a.test.bind (k := 11) ?_⟩
    · intro eq
      have bad := congrArg BitVec.toNat eq
      rw [addr_nat (by omega)] at bad
      change 72*j = 0x4000000000000000 at bad
      omega
    · exact .inl ⟨ok,rfl,rfl⟩
    intro y tested
    apply AvoidCert.bind (k := 8) (tested.update ok valid saved)
    rintro z ⟨pc,sp,r,ram⟩
    rw [← r,← ram]
    apply dentsPop pc sp
    · rw [ram,dentsOffsetPast valid _ _ (by decide) (by decide),saved.bx]
    · rw [ram,dentsOffsetPast valid _ _ (by decide) (by decide),saved.stride]
    · rw [ram,dentsOffsetPast valid _ _ (by decide) (by decide),saved.ret]
  refine ⟨12,0xfffffffffffffff2,x.ram,by decide,.inr ⟨by decide,rfl⟩,a.test.bind (k := 8) ?_⟩
  intro y tested
  have pc := tested.pc
  rw [ite_eq_right ok] at pc
  rw [← tested.ram,← tested.fault]
  apply dentsPop pc tested.sp
  · rw [tested.ram,saved.bx]
  · rw [tested.ram,saved.stride]
  · rw [tested.ram,saved.ret]

theorem DentsCopied.listEnd (a0 : DentsCopied (view h).regs (view h).ram n j (view a))
    (handler : KernelHandler w e sig) (seg : SegEnd w e sig b l h k a)
    (bound : j ≤ 56) (valid : Fcntl.Valid n)
    (dir : memLoad (view h).ram (ofilePointer n + 4) 32 = 2) :
    ∃ cost, Resume.PlanCost e sig (DentsLeaf w e sig) cost k a fun t c =>
      ListEnd w e sig b l h t c ∧ Span e sig (DentsLeaf w e sig) k a t c ∧
      ((view c).regs[0].toInt < 0 ∨ ((view a).regs[0] = 0 ∧
        (view c).regs[0] = BitVec.ofNat 64 (72*j) ∧
        memLoad (view c).ram (ofilePointer n + 16) 64 = (view a).regs[12])) := by
  obtain ⟨cost,r,data,nb,effect,cert⟩ := a0.listFinish bound valid
  have path := Registry.PC.Avoid.followOther (i := k) (Widen.input fun _ hp => DentsProtected.input hp)
    handler seg.ready seg.kernel cert (.refl _)
  refine ⟨cost,path.history.weaken ?_⟩
  rintro u f ⟨span,_,rd,kc,kp,dk,mx,x,out,mt⟩
  obtain ⟨last,kept⟩ := dentsSegment (b := b) seg.ready rd kc kp dk mx span
  have all := seg.trans last
  have fr : Frame DentsProtected h.cpu.external f.cpu.external :=
    (a0.base.frame.mono fun _ hp => hp.before).trans kept
  have fields : Frame TableBytes h.cpu.external f.cpu.external := fr.mono fun _ hp => .inr hp
  have lastFrame : Frame Inputs data (view f).ram := out.ram ▸ mt.mem
  have ram : data = memStore (view a).ram (ofilePointer n + 16) (view a).regs[12] ∨
      data = (view a).ram := effect.imp (fun ok => ok.2.2) And.right
  have changeAt := directoryChange (x := view a) a0.base.frame valid dir ram lastFrame fields
  refine ⟨?_,span,?_⟩
  · refine ⟨⟨all.body,all.ready,all.kernel,all.kept,all.data,all.backing,all.tables,all.memory,
      all.prior,all.mx,mt.pc.trans out.pc,by rw [mt.regs,out.sp],by rw [mt.regs,out.bx],
      by rw [mt.regs,out.stride],fr.mono fun _ hp => .inl (.inl hp),?_,TableBytes.channels fields⟩,?_,changeAt⟩
    · intro rt
      exact rt.fields fields fun p _ _ hp => all.backing p hp
    · rw [mt.regs,out.value]
      exact nb
  · rw [mt.regs,out.value]
    rcases effect with ⟨ok,len,store⟩ | ⟨neg,_⟩
    · refine .inr ⟨ok,len,?_⟩
      rw [lastFrame.load (n := 64) (ofile16Inputs valid),store,word64_at]
    · exact .inl neg

theorem listEarly {cost : Nat} {r : Addr}
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e h) (kc : KernelState h)
    (nb : r ≠ KernelObjects.Dispatch.kBlock)
    (proof : Framed.Proof cost (view h) (Spilled (view h).regs (view h).ram r)) :
    Resume.PlanCost e sig (Direct.NetRun.DenialVisit.Leaf HistKept w e sig) cost l h
      (fun t c => ListEnd w e sig b l h t c ∧ (view c).regs[0] = r) := by
  refine (VisitChmod.followLeafV (k := l) b handler rd kc proof).weaken ?_
  rintro t c ⟨_,seg,z,out,mt⟩
  have back : StatReturn (view h).regs z.ram r z :=
    ⟨out.pc,out.sp,out.bx,out.stride,out.value,rfl⟩
  obtain ⟨last,value⟩ := back.endAt mt seg (out.frame.mono fun _ hp => hp.2) nb
  have fr : Frame dentsKeep (view h).ram (view c).ram :=
    (out.frame.mono (Q := dentsKeep) fun _ hp => hp.2.1).trans (mt.mem.mono fun _ hp => hp.1)
  exact ⟨⟨last,value,Change.ofRead (reads fr)⟩,by rw [mt.regs,out.value]⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h : PlatformState} {i : Fin 16} {l : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem listSplit (pc : (view h).pc = 0x2043b0) (ae : AllowedEntry i (view h)) :
    (∃ (cost : Nat) (r : Addr), 0 < cost ∧ r.toInt < 0 ∧ r ≠ KernelObjects.Dispatch.kBlock ∧
      Framed.Proof cost (view h) (Spilled (view h).regs (view h).ram r)) ∨
    ((view h).regs[6].toNat < 32 ∧ Fcntl.Valid (fstatNumber h i) ∧
      memLoad (view h).ram (ofilePointer (fstatNumber h i) + 4) 32 = 2 ∧
      72 ≤ (view h).regs[1].toNat) := by
  by_cases small : (view h).regs[6].toNat < 32
  · by_cases slot : Fcntl.Valid (Fcntl.file (view h).ram i (view h).regs[6])
    · by_cases dir : memLoad (view h).ram (ofilePointer (fstatNumber h i) + 4) 32 = 2
      · by_cases space : 72 ≤ (view h).regs[1].toNat
        · exact .inr ⟨small,slot,dir,space⟩
        · exact .inl ⟨48,0xffffffffffffffea,by decide,by decide,by decide,AvoidCert.atPc pc
            (Framed.getdentsShort _ _ _ i ae.proc ae.sp ae.ret ae.cap small slot dir
              (Nat.lt_of_not_ge space))⟩
      · exact .inl ⟨45,0xffffffffffffffec,by decide,by decide,by decide,AvoidCert.atPc pc
          (Framed.getdentsNotDir _ _ _ i ae.proc ae.sp ae.ret ae.cap small slot dir)⟩
    · exact .inl ⟨36,0xfffffffffffffff7,by decide,by decide,by decide,AvoidCert.atPc pc
        (Framed.getdentsSlot _ _ _ i ae.proc ae.sp ae.ret ae.cap small slot)⟩
  · exact .inl ⟨32,0xfffffffffffffff7,by decide,by decide,by decide,AvoidCert.atPc pc
      (Framed.getdentsAbove _ _ _ i ae.proc ae.sp ae.ret ae.cap (Nat.le_of_not_gt small))⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open VisitStatPath (vFollowLeaf vOutPlanS)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h c : PlatformState} {i : Fin 16} {l k j : Nat}

theorem DentsInput.sendList (fd : DentsInput w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b l h k c) (bound : j ≤ 56)
    (buf : DentsCopy (view h).regs (view h).ram (fstatNumber h i) j (view c)) :
    ∃ cost, Resume.PlanCost e sig (DentsVisit w e sig b) cost k c (ListEnd w e sig b l h) := by
  have ctx := fd.ctx.afterDents seg buf.base.frame
  obtain ⟨n,track⟩ := buf.trackS bound fd.entry.proc ctx
  have copy := vOutPlanS (B := DentsVisitStep w e sig) (base := b) (k := k) handler
    ctx.ready seg.kernel
    (filesRestricted seg ctx.ready.world hm) fd.entry.slot
    (fun hit => .inr (.inr ⟨i,hit⟩)) track
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (n+1+len) k c
      (ListEnd w e sig b l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨n+1+len,path⟩
  apply RunGuardCold.Cost.bindVariable copy
  rintro t d ⟨middle,y,res,mt⟩
  obtain ⟨len,path⟩ := (buf.copied res mt).listEnd handler (seg.trans middle) bound fd.valid fd.dir
  exact ⟨len,(path.map (Q := DentsVisit w e sig b) fun _ _ _ _ _ hit =>
    ⟨.inr (.inl hit),dentsPaired ctx.ready.world hit⟩).weaken fun out => out.1⟩

theorem DentsPacked.finishList (packed : DentsPacked w e sig b (fstatNumber h i) l h k c)
    (fd : DentsInput w e i h) (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (DentsVisit w e sig b) cost k c (ListEnd w e sig b l h) := by
  obtain ⟨seg,base,pc,count,bound,cur⟩ := packed
  have first := vFollowLeaf (B := DentsVisitStep w e sig) (base := b) (k := k) handler
    seg.ready seg.kernel (fun hit => .inl hit) (cur.copy base pc)
  suffices ∃ len, Resume.PlanCost e sig (DentsVisit w e sig b) (7+len) k c
      (ListEnd w e sig b l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨7+len,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t a ⟨_,front,x,buf,mt⟩
  exact fd.sendList handler hm (seg.trans front) bound (buf.transfer mt)

theorem listBody {n : Nat} {ip : Addr} {a : PlatformState} {x y : View}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 11 0x200cae x)
    (mt : Matches x (view h)) (ae : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (DentsVisit w e sig b) cost l h
      (ListEnd w e sig b l h) := by
  have pc : (view h).pc = 0x2043b0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  rcases listSplit pc ae with ⟨cost,r,pos,_,nb,proof⟩ | ⟨small,slot,dir,space⟩
  · have path := listEarly (b := b) (l := l) handler rd kc nb proof
    exact ⟨cost,pos,(path.map (Q := DentsVisit w e sig b)
      fun _ _ _ _ _ hit => dentsOrdinary rd.world hit).weaken fun out => out.1⟩
  have ctx := resolveInputs src call pre ent hist fresh hd mt ae (.zero _ _) (.refl _) rd
  have fd : DentsInput w e i h := ⟨ctx.context,ae,small,slot,dir,space⟩
  obtain ⟨cost,pos,path⟩ := fd.directoryV (b := b) (l := l) handler pc kc hm
  obtain ⟨len,run⟩ := RunGuardCold.Cost.bindVariable path (S := ListEnd w e sig b l h)
    fun packed => packed.finishList fd handler hm
  exact ⟨cost+len,by omega,run⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
