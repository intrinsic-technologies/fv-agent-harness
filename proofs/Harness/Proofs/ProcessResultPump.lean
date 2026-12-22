import Harness.Proofs.ProcessResultPumpCalls
import Harness.Proofs.ProcessResultPumpCopy
import Harness.Proofs.ProcessResultPumpPoll
import Harness.Proofs.ProcessDisclosurePrefix

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure
open ResultIO (captureLimit)
open Kernel.Spec.Guarantees.ProcessView (BytesAt)

variable {r : KernelRun} {k n i j start : Nat} {a : Tools.Action} {f : Frame}
  {s t : CPU} {stop : Prop} {live : Live} {es previous : List ResultIO.Event}
  {row : ResultIO.Row} {first fork shut e p : ResultIO.Event} {all bs : Bytes}

def PumpReads (r : KernelRun) (k n : Nat) : Prop :=
  ∀ row e, Capture.Visit r k n e → ResultIO.PipeRead r row e → 0 < e.code r →
    ∃ data, BytesAt (r.state e.resume) 1 (e.buf r) data ∧
      e.code r = data.length ∧ data.length ≤ 4096

namespace DrainLoop

private structure History (r : KernelRun) (row : ResultIO.Row) (previous : List ResultIO.Event) (all : Bytes) : Prop where
  pump : Capture.Pump r previous
  extend : ∀ {rest out eof}, ResultIO.Drain r row rest out eof →
    ResultIO.Drain r row (previous ++ rest) (all ++ out) eof

private theorem History.retry (h : History r row previous all) (read : ResultIO.PipeRead r row e)
    (again : e.code r = -11) (poll : Polled r p) :
    History r row (previous ++ [e,p]) all := by
  constructor
  · intro x hit
    rcases List.mem_append.mp hit with old | new
    · exact h.pump x old
    simp only [List.mem_cons,List.not_mem_nil,or_false] at new
    rcases new with rfl | rfl
    · exact .inl ⟨read.1,read.2.1,read.2.2.1⟩
    · exact .inr poll.1
  · intro rest out eof tail
    rw [List.append_assoc]
    exact h.extend (.poll read again poll.1 poll.2.1 poll.2.2 tail)

private theorem History.beforeRead (h : History r row previous all)
    (opened : Opened r k row first fork shut) :
    PumpPrefix r k (first :: fork :: shut :: previous) :=
  ⟨first,fork,shut,row,previous,rfl,opened,h.pump⟩

private theorem History.afterRead (h : History r row previous all)
    (opened : Opened r k row first fork shut) (read : ResultIO.PipeRead r row e) :
    Capture.Pump r (previous ++ [e]) ∧ PumpPrefix r k (first :: fork :: shut :: (previous ++ [e])) := by
  have pump : Capture.Pump r (previous ++ [e]) := by
    intro x hit
    rcases List.mem_append.mp hit with old | new
    · exact h.pump x old
    obtain rfl := List.mem_singleton.mp new
    exact .inl ⟨read.1,read.2.1,read.2.2.1⟩
  exact ⟨pump,first,fork,shut,row,previous ++ [e],rfl,opened,pump⟩

private theorem History.chunk (h : History r row previous all) (read : ResultIO.PipeRead r row e)
    (pos : 0 < e.code r) (data : BytesAt (r.state e.resume) 1 (e.buf r) bs)
    (size : e.code r = bs.length) : History r row (previous ++ [e]) (all ++ bs) := by
  constructor
  · intro x hit
    rcases List.mem_append.mp hit with old | new
    · exact h.pump x old
    obtain rfl := List.mem_singleton.mp new
    exact .inl ⟨read.1,read.2.1,read.2.2.1⟩
  · intro rest out eof tail
    rw [List.append_assoc,List.append_assoc]
    exact h.extend (.more read pos data size tail)

private theorem visits (session : PumpSession r k n i f a live stop)
    (now : live es j t) : Capture.Visits r k n es :=
  ⟨i,f,j,[],session.bound now,by rw [List.append_nil]; exact (session.past now).calls⟩

private theorem observeRead (session : PumpSession r k n i f a live stop)
    (prefixReads : Capture.PrefixReads r k n) (opened : Opened r k row first fork shut)
    (history : History r row previous all) (args : Capture.Reading r e)
    (now : live (first :: fork :: shut :: (previous ++ [e])) e.resume t) :
    ResultIO.PipeRead r row e ∧ Capture.Visit r k n e := by
  obtain ⟨⟨lo,_,_,issued⟩,next,_⟩ := (session.past now).calls.2.1 e (by simp)
  exact ⟨prefixReads _ _ _ _ _ _ (visits session now) opened.pipe opened.free opened.created
    opened.forked opened.shutNr opened.shutFd history.pump args,lo,issued,next,session.bound now⟩

private theorem keptPrefix (all bs : Bytes) :
    all.take captureLimit ++ bs.take (captureLimit - (all.take captureLimit).length) =
      (all ++ bs).take captureLimit := by
  rw [List.take_append,List.length_take,show captureLimit - min captureLimit all.length =
    captureLimit - all.length by omega]

private def Finished (r : KernelRun) (k n : Nat) (a : Tools.Action) (s : CPU) (live : Live)
    (start : Nat) (row : ResultIO.Row) (first fork shut : ResultIO.Event) : Prop :=
  ∃ (reads : List ResultIO.Event) (close : ResultIO.Event) (all : Bytes) (eof : Bool) (u : CPU),
    start ≤ close.resume ∧ live (first :: fork :: shut :: (reads ++ [close])) close.resume u ∧
    Parent a s u 0x1d10 ∧ Capture.Window r k n row first fork shut reads close ∧
    ResultIO.Drain r row reads all eof ∧ (gpr u 14).toInt = fork.code r ∧
    (gpr u 3).toNat = (all.take captureLimit).length ∧
    Resident u.external 0x100042350 (all.take captureLimit)

private theorem lastRead (session : PumpSession r k n i f a live stop)
    (entry : Entry s f a) (opened : Opened r k row first fork shut)
    (history : History r row previous all) (read : ResultIO.PipeRead r row e)
    (last : e.code r ≤ 0) (noRetry : e.code r ≠ -11)
    (le : start ≤ j) (now : live (first :: fork :: shut :: (previous ++ [e])) j t)
    (h : AtLoop a s t 0x1cff (fork.code r) (all.take captureLimit)) :
    stop ∨ Finished r k n a s live start row first fork shut := by
  obtain ⟨pump,before⟩ := history.afterRead opened read
  rcases runClose session entry before now h with cut | ⟨close,u,lt,done,hu,nr,fd⟩
  · exact .inl cut
  have drain := history.extend (.endRead read last noRetry)
  rw [List.append_nil] at drain
  exact .inr ⟨previous ++ [e],close,all,_,u,by omega,done,hu.toParent,
    ⟨visits session done,opened.pipe,opened.free,opened.created,opened.forked,
      opened.shutNr,opened.shutFd,pump,nr,fd⟩,drain,hu.child,hu.count,hu.output⟩

private theorem payload (session : PumpSession r k n i f a live stop)
    (readData : PumpReads r k n) (read : ResultIO.PipeRead r row e)
    (visit : Capture.Visit r k n e) (pos : 0 < e.code r) (ptr : e.buf r = 0x100040350)
    (now : live es e.resume t) :
    ∃ data, BytesAt (r.state e.resume) 1 (e.buf r) data ∧ e.code r = data.length ∧
      data.length ≤ 4096 ∧ Resident t.external 0x100040350 data := by
  obtain ⟨data,raw,eq,len⟩ := readData row e visit read pos
  refine ⟨data,raw,eq,len,?_⟩
  rw [ptr] at raw
  have area : Area 0x100040350 data.length := by
    have base : (0x100040350 : Word).toNat = 0x100040350 := rfl
    exact .inl (by omega)
  exact (ProcessTools.buffer_iff (s := {t with GPR := (r.state e.resume).cpu.GPR})
    (a := 0x100040350) (bs := data) (session.here now).project (session.maps now) area).mpr raw

private theorem drain (session : PumpSession r k n i f a live stop)
    (prefixReads : Capture.PrefixReads r k n) (readData : PumpReads r k n)
    (entry : Entry s f a) (opened : Opened r k row first fork shut)
    (history : History r row previous all) (le : start ≤ j)
    (now : live (first :: fork :: shut :: previous) j t)
    (h : AtLoop a s t 0x1cb9 (fork.code r) (all.take captureLimit))
    (fuel : Nat) (bound : k+n-j ≤ fuel) :
    stop ∨ Finished r k n a s live start row first fork shut := by
  induction fuel using Nat.strongRecOn generalizing previous all j t with
  | ind fuel ih =>
    rcases runRead session entry (history.beforeRead opened) now h with cut | ⟨rd,b,progress,back,hb,args,ptr,code⟩
    · exact .inl cut
    have seen : live (first :: fork :: shut :: (previous ++ [rd])) rd.resume b := back
    obtain ⟨read,visit⟩ := observeRead session prefixReads opened history args seen
    obtain ⟨c,path,regs,hc⟩ := dispatchRead entry hb code
    rcases session.route seen (pumpRoute path.route) with cut | ⟨m,rm,here⟩
    · exact .inl cut
    unfold branch at hc
    by_cases again : rd.code r = -11
    · rw [ite_eq_left again] at hc
      rcases runPoll session entry (history.afterRead opened read).2 here hc with cut | ⟨p,l,u,ml,later,hu,poll⟩
      · exact .inl cut
      have smaller : k+n-l < fuel := by have := session.bound later; omega
      have more : live (first :: fork :: shut :: (previous ++ [rd,p])) l u := by
        change live (first :: fork :: shut :: ((previous ++ [rd]) ++ [p])) l u at later
        rw [List.append_assoc] at later
        exact later
      exact ih _ smaller (history.retry read again poll) (by omega) more hu (Nat.le_refl _)
    rw [ite_eq_right again] at hc
    by_cases last : rd.code r ≤ 0
    · rw [ite_eq_left last] at hc
      exact lastRead session entry opened history read last again (by omega) here hc
    rw [ite_eq_right last] at hc
    have pos : 0 < rd.code r := by omega
    obtain ⟨data,raw,eq,len,bytes⟩ := payload session readData read visit pos ptr seen
    have count : (gpr c 0).toNat = data.length := by
      rw [regs]
      have small := (gpr b 0).isLt
      rw [BitVec.toInt_eq_toNat_cond] at code
      split at code <;> omega
    obtain ⟨u,copy,hu⟩ := hc.consume entry (bs := data) (by rw [path.mem]; exact bytes) len count
    rw [keptPrefix] at hu
    rcases session.route here copy with cut | ⟨l,ml,later⟩
    · exact .inl cut
    have smaller : k+n-l < fuel := by have := session.bound later; omega
    exact ih _ smaller (history.chunk read pos raw eq) (by omega) later hu (Nat.le_refl _)

end DrainLoop

theorem partialPump (prefixReads : Capture.PrefixReads r k n) (readData : PumpReads r k n) :
    PartialPump r k n := by
  intro i f a live j s t row first fork shut stop session _ entry now parent opened child fd
  obtain ⟨u,path,hu⟩ := DrainLoop.beginDrain parent child fd
  rcases session.route now path with cut | ⟨l,jl,here⟩
  · exact .inl cut
  have empty : DrainLoop.History r row [] [] :=
    ⟨fun _ hit => False.elim (List.not_mem_nil hit),fun tail => tail⟩
  exact DrainLoop.drain session prefixReads readData entry opened empty jl here hu _ (Nat.le_refl _)

theorem pump (prefixReads : Capture.PrefixReads r k n) (capture : Capture.Contract r k n) :
    Pump r k n := pump_of_partial (partialPump prefixReads capture.read)

end JobChannel.HTTPS.Agent.ProcessResults.Run
