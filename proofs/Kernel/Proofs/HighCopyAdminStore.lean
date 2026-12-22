import Kernel.Proofs.HighCopyAdminRead
import Kernel.Proofs.HighCopyAdminSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit.Reply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc next s dst : Addr} {h n i j : Nat}
  {r : BitVec 5} {d : Disp}

theorem ordinary {Q : View → Prop} (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (ans : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (cert : LoaderBoundary.Direction.Guard n (view x) Q)
    (tables : ∀ y, Q y → Frame BootPT.area x.cpu.external y.ram) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) n i x (fun _ y =>
      Step w e h x y ∧ ∃ a, Q a ∧ Matches a (view y) ∧
        Frame (Resume.StableByte w) a.ram y.cpu.external) := by
  have path := StringStep.guarded (sig := sig) (i := i) he ready.toReady cert.direction
  apply (path.history.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).weaken
  rintro j y ⟨steps,_,strings,live,a,out,mt,fr⟩
  have quiet := steps.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1.1
  have post := ready_quiet ready live quiet ((tables a out).trans
    (fr.mono fun _ hp => Inputs.stable ready.cpu.world (Direct.Inputs.tables hp)))
  have span := pollSpan (w := w) ready.dma (steps.map fun _ _ _ _ _ g => .inl g.1)
  have after := ans.through ready.dma span poll
  exact ⟨⟨post,strings,after.1,after.2,(poll.through ready.dma span).2⟩,a,out,mt,fr⟩

structure Buffer (dst : Addr) : Prop where
  inside : Inside Workspace dst 64
  lo : 0x123fd60 ≤ dst.toNat
  hi : dst.toNat+64 ≤ 0x1240000

omit [Kernel.Proofs.NetworkConfig] in
theorem Buffer.stable (buf : Buffer dst) (hw : valid w) (lt : j < 64) :
    Resume.StableByte w (dst+bump j) :=
  Inputs.stable hw (.inl (buf.inside.byte j lt))

def Off (w : InitialWorld) (dst p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window dst.toNat 64 p

omit [Kernel.Proofs.NetworkConfig] in
theorem untouched {m : Ram} {P : Addr → Prop} (buf : Buffer dst) (bound : n+8 ≤ 64)
    (v : Addr) (sep : ∀ p, P p → ¬ Window (dst.toNat+n) 8 p) :
    Frame P m (memStore m (dst+bump n) v) := by
  have := buf.hi
  have loc : (dst+bump n).toNat = dst.toNat+n := addr_sum _ _ (by omega)
  exact Frame.afterWrite m (dst+bump n) v (.refl _) (by omega) (by
    intro p hp a b
    exact sep p hp ⟨by omega,by omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem written {m : Ram} (backed : FlowCert.DmaBacked x.cpu.external)
    (bound : n+8 ≤ 64) (lo : n ≤ j) (hi : j < n+8) :
    peek (memStore m (dst+bump n) (word h n x)) (dst+bump j) =
      peek x.cpu.external (bump (slot h)+bump j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have lt : k < 64 / 8 := by omega
  rw [← bump_add,← BitVec.add_assoc,← BitVec.add_assoc]
  refine Eq.trans (memStore_getElem?_self_of_le m (dst+bump n) (word h n x) (by decide) k lt) ?_
  rw [word,storedByte_memLoad _ _ k lt]
  have present := backed _ (DmaRun.acq_dma _ ((DmaRun.acq_inside h n 8 bound).byte k lt))
  change some ((peek x.cpu.external (bump (slot h)+bump n+bump k)).getD 0) = _
  change (peek x.cpu.external (bump (slot h)+bump n+bump k)).isSome at present
  cases eq : peek x.cpu.external (bump (slot h)+bump n+bump k) with
  | some _ => rfl
  | none => rw [eq] at present; contradiction

structure Written (w : InitialWorld) (e : PlatformEnv) (dst : Addr) (h n : Nat)
    (next : Addr) (x y : PlatformState) : Prop extends Step w e h x y where
  pc : y.cpu.RIP = next
  regs : y.cpu.GPR = x.cpu.GPR
  frame : Frame (Off w dst) x.cpu.external y.cpu.external
  bytes : ∀ j, j < 64 → (n ≤ j ∧ j < n+8 ∨
    peek x.cpu.external (dst+bump j) = peek x.cpu.external (bump (slot h)+bump j)) →
      peek y.cpu.external (dst+bump j) = peek y.cpu.external (bump (slot h)+bump j)

theorem storeResult (ready : NicBar.Ready w e x)
    (step : Step w e h x y) (ip : y.cpu.RIP = next) (regs : y.cpu.GPR = x.cpu.GPR)
    (buf : Buffer dst) (bound : n+8 ≤ 64)
    (fr : Frame (Resume.StableByte w)
      (memStore x.cpu.external (dst+bump n) (word h n x)) y.cpu.external) :
    Written w e dst h n next x y := by
  refine ⟨step,ip,regs,?_,?_⟩
  · refine (untouched buf bound _ ?_).trans (fr.mono fun _ hp => hp.1)
    intro p hp hit
    apply hp.2
    unfold Window at *
    omega
  · intro j lt old
    have atByte : DmaRun.AcqArea (bump (slot h)+bump j) := by
      have q := (DmaRun.acq_inside h j 1 (by omega)).byte 0 (by decide)
      simpa using q
    rw [fr _ (buf.stable ready.cpu.world lt),step.acq _ atByte]
    by_cases hit : n ≤ j ∧ j < n+8
    · exact written ready.dmaBacked bound hit.1 hit.2
    · have high := buf.hi
      have loc : (dst+bump j).toNat = dst.toNat+j := addr_sum _ _ (by omega)
      have away : ¬ Window (dst.toNat+n) 8 (dst+bump j) := by unfold Window; omega
      have keep := untouched (m := x.cpu.external) (P := fun p => ¬ Window (dst.toNat+n) 8 p)
        buf bound (word h n x) (fun _ hp => hp)
      exact (keep _ away).trans (old.resolve_left hit)

theorem store {src : BitVec 3}
    (site : Site pc (Form.store64 0x48 src (.base 6 d)))
    (no : (pc == 0x202310) = false) (delta : d.value = bump n)
    (bound : n+8 ≤ 64) (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ans : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external) (ip : x.cpu.RIP = pc)
    (buf : Buffer dst) (si : x.cpu.GPR[6] = dst)
    (value : (view x).reg (Form.operandReg 0x48 src) = word h n x) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 1 i x
      (fun _ => Written w e dst h n (pc+bump (3+(AddrMode.base 6 d).tail.length)) x) := by
  have high := buf.hi
  have low := buf.lo
  change (view x).regs[6] = dst at si
  have pos : (dst+bump n).toNat = dst.toNat+n := addr_sum _ _ (by omega)
  have cert : LoaderBoundary.Direction.Guard 1 (view x) (fun y =>
      y.pc = pc+bump (3+(AddrMode.base 6 d).tail.length) ∧ y.regs = x.cpu.GPR ∧
      y.ram = memStore x.cpu.external (dst+bump n) (word h n x)) := by
    refine .issue (LoaderBoundary.Direction.stamp _ _ _ site no (fun _ _ => rfl)) ip ?_
      (fun _ => ?_) (fun _ => .done ⟨?_,rfl,?_⟩)
    · change Inside Workspace ((view x).regs[6]+d.value) 8
      rw [si,delta]
      exact buf.inside.sub n 8 bound
    · change NicExec.SafeJournal (Write.store ((view x).regs[6]+d.value)
        ((view x).reg (Form.operandReg 0x48 src))).journal
      rw [si,delta]
      apply NicExec.SafeJournal.store <;> unfold Separate <;>
        simp only [BitVec.reduceToNat,pos] <;> omega
    · exact congrArg (fun p : Addr => p+bump (3+(AddrMode.base 6 d).tail.length)) ip
    · change memStore x.cpu.external ((view x).regs[6]+d.value)
        ((view x).reg (Form.operandReg 0x48 src)) = _
      rw [si,delta,value]
  refine (ordinary he ready ans poll cert ?_).weaken ?_
  · rintro a ⟨_,_,ram⟩
    rw [ram]
    apply untouched buf bound
    intro p hp
    unfold BootPT.area at hp
    unfold Window
    omega
  · rintro j y ⟨step,a,⟨rip,regs,ram⟩,mt,fr⟩
    rw [ram] at fr
    exact storeResult ready step (mt.pc.trans rip) (mt.regs.trans regs) buf bound fr

end Kernel.Proofs.Direct.NicAdmin.Submit.Reply
