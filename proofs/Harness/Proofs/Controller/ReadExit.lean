import Harness.Proofs.Controller.Listening
import Harness.Proofs.Controller.ReplyBodySites
import Harness.Proofs.Controller.ReplyStore

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
variable {r : ReplyHead} {ed : Edition} {cfg : Harness.Config}
variable [Separate σ]

def afterReadPc (s : X86.State σ) :=
  if dword s 13 == 0 then 0x1c1 else 0x1b9

theorem readExit (file : inputMain.found img) (start : Listening img origin d)
    (p : Reading img origin s 0x1b0) :
    ∃ t, Compiled.Route inputMain s t ∧ FrameAt img t (afterReadPc s) 2 [] ∧
      gpr t = gpr s ∧ Binary.Change s t driveSP.toNat (driveSP.toNat+8) ∧
      memLoad t.external driveSP 64 = gpr s 7 := by
  obtain ⟨a,ha,ea,test⟩ := at1b0 (Compiled.start (p.point.site file))
  have base : gpr a 5 + (-64#64) = driveSP := by rw [ea,p.bp start,p.sp]
  have mem := (start.space.move p.delta).move (Binary.Change.still (lo := 0) (hi := 0) ha.mem)
  obtain ⟨b,w,flags⟩ := at1b3 ha.toSite (by rw [base]; exact mem.stack.write _ _)
  rw [base] at w
  have mb := mem.move w.change
  have pb := (p.point.toPlaced.advance ha).modified w.change (by decide) w.ready w.rip
  obtain ⟨t,ht,et⟩ := at1b7 (Compiled.start (pb.site file))
  have same : cond b 4 = cond a 4 := by rw [CoreTransfer.cond,CoreTransfer.cond,flags]
  rw [same,test] at ht
  have eq := et.trans (w.regs.trans ea)
  have sp : stackPtr t = driveSP := (congrFun eq 4).trans p.sp
  have dest := (mb.move (Binary.Change.still (lo := 0) (hi := 0) ht.mem)).frame sp (pb.advance ht)
  refine ⟨t,(w.recorded ha).join ht.encoded,dest,eq,((Binary.Change.still ha.mem).then w.change).then
    (.still ht.mem),?_⟩
  rw [ht.mem,w.mem,← ea]
  exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.access.mem w.access.low

theorem skipParse [StackModel σ] (file : inputMain.found img) (start : Listening img origin d)
    (p : Reading img origin s 0x1b0) (bad : gpr s 13 = v) (status : v = 1 ∨ v = 2) :
    ∃ t, Compiled.Route inputMain s t ∧ FrameAt img t 0x79 2 [] ∧
      gpr t 13 = v ∧ gpr t 15 = 0 ∧ stackPtr t = driveSP ∧
      Binary.Change s t driveSP.toNat (driveSP.toNat+8) := by
  obtain ⟨u,path,pu,regs,ch,_⟩ := readExit file start p
  have pc : afterReadPc s = 0x1b9 := by
    rw [afterReadPc,dword,bad]
    rcases status with rfl|rfl <;> rfl
  rw [pc] at pu
  obtain ⟨a,ha,ea⟩ := at1b9 (Compiled.start (pu.site file))
  obtain ⟨t,ht,et⟩ := at1bc ha
  exact ⟨t,path.join ht.encoded,pu.move ht (by change gpr t 4 = _; rw [et,ea]; rfl),
    by rw [et,ea,regs]; exact bad,by rw [et,ea,BitVec.xor_self]; rfl,
    by change gpr t 4 = _; rw [et,ea,regs]; exact p.sp,ch.then (.still ht.mem)⟩

end JobChannel.Controller
