import Kernel.Proofs.ServiceBootInputs
import Kernel.Proofs.NicBarConfig

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open RunIngress
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i j k : Nat} {b x y c : PlatformState} {o : StepObs}
  {pc next base last : Addr} {r : BitVec 5} {off : Nat} {src : Source}

private theorem advances (ret : Retirement w e sig next off src k x y o) :
    x.cpu.RIP.toNat < y.cpu.RIP.toNat := by
  obtain ⟨a,_,_,⟨ext,am,site,inc,_⟩,ip,_⟩ := ret.site
  obtain ⟨t,issue,rfl,_⟩ := ret.bus
  have endPc : (complete e (raiseSignal (sig k) x) t).1.cpu.RIP = next := issue.raw.pc
  have len : 0 < (encoding ext am src).length := by
    cases src <;> simp only [encoding,List.length_append,List.length_cons] <;> omega
  have bound := site.bytes.2.1
  have small : (encoding ext am src).length < 2^64 := by omega
  have total : a.toNat + (encoding ext am src).length < 2^64 := by omega
  change a + BitVec.ofNat 64 (encoding ext am src).length = next at inc
  have finish := congrArg BitVec.toNat inc
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt total] at finish
  rw [ip,endPc,← finish]
  omega

private theorem config_step (ret : Retirement w e sig next off src k x y o)
    {dst : Addr} {idx : Nat} {v : BitVec 32}
    (site : At pc dst r base idx (.imm v))
    (ip : x.cpu.RIP = pc) (reg : (view x).reg r = base)
    (bound : idx + 4 ≤ barSize) (sep : ∀ n ∈ triggers, idx + 4 ≤ n ∨ n + 4 ≤ idx) :
    o.mmioWrites = [] ∧ y.cpu.RIP = dst ∧ (view y).reg r = base := by
  let a := raiseSignal (sig k) x
  have h := ret.before.raise (sig k)
  have atPc : a.cpu.RIP = pc := (congrArg View.pc (view_raise (sig k) x)).trans ip
  have atReg : (view a).reg r = base := by rw [view_raise]; exact reg
  obtain ⟨t,issue⟩ := site.issue h.toReady ret.clear h.root h.boot h.slots h.backed atPc atReg
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (ret.edge.symm.trans issue.step.retire)
  have exactStore : Retirement w e sig dst idx (.imm v) k x
      (complete e a t).1 (complete e a t).2 :=
    ⟨ret.before,ret.clear,⟨pc,r,base,site,ip,reg⟩,t,issue,rfl,rfl⟩
  have regs : (view (complete e a t).1).regs = (view a).regs := issue.raw.regs
  refine ⟨exactStore.events.trans (events_config ret.before.precise.ready.events bound sep v),
    issue.raw.pc,?_⟩
  rw [View.reg,regs]
  exact atReg

inductive ConfigStores (r : BitVec 5) (base last : Addr) : Addr → Prop
  | done : ConfigStores r base last last
  | write {pc dst : Addr} {idx : Nat} {v : BitVec 32} :
      At pc dst r base idx (.imm v) → idx + 4 ≤ barSize →
      (∀ n ∈ triggers, idx + 4 ≤ n ∨ n + 4 ≤ idx) →
      ConfigStores r base last dst → ConfigStores r base last pc

private theorem resume_store (ret : Retirement w e sig next off src k x y o)
    (ip : x.cpu.RIP = pc) (reg : (view x).reg r = base)
    (seq : ConfigStores r base last pc) (limit : y.cpu.RIP.toNat ≤ last.toNat) :
    o.mmioWrites = [] ∧ ConfigStores r base last y.cpu.RIP ∧ (view y).reg r = base := by
  cases seq with
  | done =>
    have lt := advances ret
    rw [ip] at lt
    exact (Nat.not_lt.mpr limit lt).elim
  | write site bound sep tail =>
    obtain ⟨none,eq,regs⟩ := config_step ret site ip reg bound sep
    exact ⟨none,eq.symm ▸ tail,regs⟩

private def AtStore (e : PlatformEnv) (sig : SignalSchedule) (r : BitVec 5)
    (base last : Addr) (i : Nat) (b : PlatformState) (k : Nat) (x : PlatformState) :=
  x.cpu.RIP.toNat ≤ last.toNat →
    ConfigStores r base last x.cpu.RIP ∧ (view x).reg r = base ∧ x.nic.dev.ctrl = {} ∧
    Span e sig (BootCheck e sig) i b k x

private def StoreProgress (e : PlatformEnv) (sig : SignalSchedule) (r : BitVec 5)
    (base last : Addr) (i : Nat) (b : PlatformState) (k : Nat) (x : PlatformState) :=
  (x.cpu.Event_Blocked.NMI_BLOCKED = false → AtStore e sig r base last i b k x) ∧
  (x.cpu.Event_Blocked.NMI_BLOCKED = true →
    ∀ {d u}, Edge e sig k x d u → AtStore e sig r base last i b (k+1) d)

private theorem store_progress (pre : StoreProgress e sig r base last i b k x)
    (edge : Edge e sig k x y o) (step : Checked w e sig k x y o) :
    StoreProgress e sig r base last i b (k+1) y := by
  rcases step with irq | ⟨_,_,_,ret⟩
  · cases irq with
    | enter _ trip =>
      refine ⟨fun free => Bool.noConfusion (free.symm.trans trip.trip.block.2),?_⟩
      intro _ d u leave
      obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (leave.symm.trans trip.trip.leave)
      intro bound
      have same := Live.resumeMatches trip
      have pcEq := trip.trip.restore.resumes.2.1
      rw [pcEq] at bound
      obtain ⟨seq,reg,ctrl,hist⟩ := pre.1 trip.trip.block.1 bound
      obtain ⟨en,dev⟩ := BootCheck.idle edge ctrl trip.trip.delivery.quiet.2.2
      obtain ⟨lv,after⟩ := BootCheck.idle trip.trip.leave (by rw [dev,ctrl])
        trip.trip.restore.quiet.2.2
      refine ⟨pcEq.symm ▸ seq,?_,by rw [after,dev,ctrl],(hist.snoc edge en).snoc trip.trip.leave lv⟩
      rw [View.reg,same.regs]
      exact reg
    | leave trip =>
      exact ⟨fun _ => pre.2 trip.trip.block.2 edge,
        fun yes => Bool.noConfusion (trip.boundary.free.symm.trans yes)⟩
  · refine ⟨?_,fun yes => Bool.noConfusion (ret.ready.cpu.free.symm.trans yes)⟩
    intro _ bound
    obtain ⟨seq,reg,ctrl,hist⟩ := pre.1 ret.before.cpu.free
      (Nat.le_trans (Nat.le_of_lt (advances ret)) bound)
    obtain ⟨none,tail,same⟩ := resume_store ret rfl reg seq bound
    obtain ⟨boot,dev⟩ := BootCheck.idle edge ctrl none
    exact ⟨tail,same,by rw [dev,ctrl],hist.snoc edge boot⟩

theorem ConfigStores.bootSpan (seq : ConfigStores r base last pc)
    (path : Span e sig (Checked w e sig) i b j c)
    (start : Ready w e b) (finish : Ready w e c)
    (ip : b.cpu.RIP = pc) (reg : (view b).reg r = base)
    (endPc : c.cpu.RIP = last) (ctrl : b.nic.dev.ctrl = {}) :
    Span e sig (BootCheck e sig) i b j c := by
  have init : StoreProgress e sig r base last i b i b :=
    ⟨fun _ _ => ⟨ip.symm ▸ seq,reg,ctrl,.zero _ _⟩,
      fun yes => Bool.noConfusion (start.cpu.free.symm.trans yes)⟩
  have out := path.fold (StoreProgress e sig r base last i b) init
    (fun _ _ _ _ prev edge chk => store_progress prev edge chk)
  exact (out.1 finish.cpu.free (by rw [endPc]; exact Nat.le_refl _)).2.2.2

omit [Kernel.Proofs.NetworkConfig] in
theorem responseStores : ConfigStores 14 0xa8000040 0x208cce 0x208cbe :=
  .write ip208cbe (by decide) (by decide) <|
  .write ip208cc6 (by decide) (by decide) .done

omit [Kernel.Proofs.NetworkConfig] in
theorem adminStores : ConfigStores 14 0xa8000040 0x208e20 0x208de8 :=
  .write ip208de8 (by decide) (by decide) <|
  .write ip208df0 (by decide) (by decide) <|
  .write ip208df8 (by decide) (by decide) <|
  .write ip208e00 (by decide) (by decide) <|
  .write ip208e08 (by decide) (by decide) <|
  .write ip208e10 (by decide) (by decide) <|
  .write ip208e18 (by decide) (by decide) .done

omit [Kernel.Proofs.NetworkConfig] in
theorem aenqStores : ConfigStores 12 0xb2d05e00 0x2098e2 0x2098be :=
  .write ip2098be (by decide) (by decide) <|
  .write ip2098ca (by decide) (by decide) <|
  .write ip2098d6 (by decide) (by decide) .done

end Kernel.Proofs.Direct.NicBar
