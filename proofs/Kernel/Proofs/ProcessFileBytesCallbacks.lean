import Kernel.Proofs.ProcessFileBytesSchedule
import Kernel.Proofs.ProcessFileBytesRetry
import Kernel.Proofs.ProcessOutScheduleWrite
import Kernel.Proofs.ProcessOutVectorNoFile
import Kernel.Proofs.ProcessOutsideWaitSpec
import Kernel.Proofs.BlockedOriginRegularRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold (ParkHandler ParkReturn)
open SlotModel.SysTransition
open SlotModel.Schedule (roundSlot)
open SlotModel.VectorIO.Writev (writevKeptFrame writevRetryReturn)
open ProcessOutside ProcessOutside.ScheduleProof
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {idle flag : Bool} {first n k j l : Nat}

theorem preservesRows : RowRelation Preserves where
  refl := Preserves.refl
  trans _ hi left right := left.trans right hi
  scan hw tick := Preserves.scan hw tick
  wake hw tick := Preserves.wake hw tick

private theorem keptCallback {P : Addr → Prop} {nr : Addr}
    (fields : ∀ q, FsRun.Metadata q → P q) (cert : FramedRetry P nr)
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (number : procWord (roundSlot first n) x.cpu.external 14 = nr)
    (le : j ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m r y, j < r ∧ r ≤ l ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m r y ∧ Preserves (traceWith e sig b) j r := by
  obtain ⟨m,pos,plan⟩ := cert h number
  obtain ⟨r,y,elapsed,hi,kept,_,done⟩ :=
    Preserves.callback plan h.facts.actual h.facts.covered le user
      (fun tick => ⟨tick.1,tick.2.1.mono fields,tick.2.2⟩)
  rw [number]
  exact ⟨m,r,y,by omega,hi,done,kept⟩

private theorem scalarCallback (writes : NoFilePlan) (noFile : WriteRetry)
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (scan : AtScan w e sig b k x)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 1)
    (le : j ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m r y, j < r ∧ r ≤ l ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m r y ∧ Preserves (traceWith e sig b) j r := by
  obtain ⟨ready,src⟩ := SlotModel.SysTransition.ParkHandler.writeEntry h nr
  have excluded := noFile h scan (by rw [nr]; decide)
  obtain ⟨m,pos,plan⟩ := writes (sig := sig) (k := j) (C := roundSlot first n ≠ 0)
    h.facts.boot.2.1 ready.world id src excluded ready h.facts.segments (parkCode h.facts)
  obtain ⟨r,y,elapsed,hi,kept,path,⟨res,kc⟩,_⟩ :=
    Preserves.callback plan h.facts.actual h.facts.covered le user (fun hit => hit.2)
  have checked := path.map (Q := WriteCheck w e sig (roundSlot first n ≠ 0))
    fun _ _ _ _ _ hit => hit.1
  refine ⟨m,r,y,by omega,hi,finishWrite h checked elapsed res kc
    (writeRetryReturn (retrySp_cases idle) h.facts.back src res)
    (writeKeptFrame src res) (writeDriverFrame src res) ?_ ?_,kept⟩
  · obtain ⟨_,out,rel,_⟩ := res.2.2.2.2.2.2
    exact (out.tables src).1.frame (rel.mem.mono fun _ hp =>
      Direct.HighCert.Support.inputs _ (FsRun.Records.input hp))
  obtain ⟨_,out,rel,_⟩ := res.2.2.2.2.2.2
  exact (out.tables src).2.trans (FsRun.TableBytes.channels (rel.mem.mono fun _ hp =>
    Direct.HighCert.Support.inputs _ (FsRun.Records.input (FsRun.TableBytes.records hp))))

private theorem vectorCallback (writes : VectorNoFilePlan) (noFile : WriteRetry)
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (scan : AtScan w e sig b k x)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 3)
    (le : j ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m r y, j < r ∧ r ≤ l ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m r y ∧ Preserves (traceWith e sig b) j r := by
  obtain ⟨ready,call,env,deep,fs,io⟩ := SlotModel.VectorIO.Writev.ParkHandler.writevEntry h nr
  have excluded := noFile h scan (by rw [nr]; decide)
  obtain ⟨m,pos,plan⟩ := writes (sig := sig) (j := j) (C := roundSlot first n ≠ 0)
    h.facts.boot.2.1 call env deep id excluded ready h.facts.segments fs io (parkCode h.facts)
  obtain ⟨r,y,elapsed,hi,kept,path,res,kc⟩ :=
    Preserves.callback plan h.facts.actual h.facts.covered le user (fun hit => hit.2)
  have checked := path.map (Q := WriteCheck w e sig (roundSlot first n ≠ 0))
    fun _ _ _ _ _ hit => hit.1
  obtain ⟨v,out,rel,_⟩ := res.2.2.2.2.2.2
  have mem : Frame Inputs v.ram (view y).ram :=
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  have driver : Frame RunService.DriverWord a.cpu.external y.cpu.external :=
    (out.drv.mono fun _ hp => by
      have bounds := hp.range
      exact ⟨bounds.1,bounds.2⟩).trans (mem.mono fun _ hp => hp.input)
  exact ⟨m,r,y,by omega,hi,finishWrite h checked elapsed res kc
    (writevRetryReturn (retrySp_cases idle) h.facts.back res) (writevKeptFrame res) driver
    (out.tables.frame (mem.mono fun _ hp => FsRun.Records.input hp))
    (out.chan.trans (FsRun.TableBytes.channels (mem.mono fun _ hp =>
      FsRun.Records.input (FsRun.TableBytes.records hp)))),kept⟩

theorem callbackG (bindings : RetryBindings)
    (read : FramedRetry Read.Fields 0) (write : NoFilePlan)
    (readv : FramedRetry Read.Fields 2) (writev : VectorNoFilePlan)
    (wait : WaitFrames) (poll : PollFrames) : PipeRetry.CallbackG Preserves := by
  intro w e sig b u ret idle first n flag k x j a l handler scan _ le _ user
  obtain ⟨_,saved⟩ := handler.entry.saved
  have eligible := saved.number
  simp only [Assembly.Slice.RetryNumber,List.mem_cons,List.not_mem_nil,or_false] at eligible
  rcases eligible with nr | nr | nr | nr | nr | nr
  · exact keptCallback (P := Read.Fields) (fun _ h => .inl h) read handler nr le user
  · exact scalarCallback write (writeRetry bindings) handler scan nr le user
  · exact keptCallback (P := Read.Fields) (fun _ h => .inl h) readv handler nr le user
  · exact vectorCallback writev (writeRetry bindings) handler scan nr le user
  · exact keptCallback (P := SlotModel.SysSeek.ReadByte) (fun _ h => .inl (.inl h)) wait handler nr le user
  exact keptCallback (P := SlotModel.SysSeek.ReadByte) (fun _ h => .inl (.inl h)) poll handler nr le user

theorem scanBound (callbacks : PipeRetry.CallbackG Preserves)
    (restart : ProcessPipeVisit.RestartByUserPreserves Preserves) : ScanBound :=
  PipeRetry.scheduleG preservesRows callbacks restart

end Kernel.Proofs.Direct.ProcessFileBytes
