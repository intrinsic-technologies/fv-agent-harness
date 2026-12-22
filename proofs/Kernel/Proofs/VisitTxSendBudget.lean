import Kernel.Proofs.VisitTxSendBooked
import Kernel.Proofs.EgressRunPaid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.EgressRun
open Direct.NetRun (BudgetBytes budget_eq)
open Direct.NetRun.DenialVisit (Leaf Widen LeafCert PassiveBytes)
open Direct.LoaderBoundary (Avoids AvoidCert)
open Kernel.Proofs.Registry.PC.Avoid (OtherStep OtherCert markOther)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k n : Nat} {o : StepObs} {x y : View}
  {Q : View → Prop} {q : Addr}

def Shield (q : Addr) : Prop := Low q ∧ ¬ BudgetBytes q

omit [Kernel.Proofs.NetworkConfig] in
theorem lowInput (q : Addr) (h : Low q) : Direct.Inputs q :=
  Workspace.input (.inl h)

omit [Kernel.Proofs.NetworkConfig] in
theorem shieldInput (q : Addr) (h : Shield q) : Direct.Inputs q := lowInput q h.1

structure Charge (a c : PlatformState) : Prop where
  frames : frameCount a ≤ frameCount c
  bytes : byteCount a ≤ byteCount c
  frameCap : frameCount a ≤ 1048576 → frameCount c ≤ 1048576
  byteCap : byteCount a ≤ 1073741824 → byteCount c ≤ 1073741824

omit [Kernel.Proofs.NetworkConfig] in
theorem Charge.same (fr : Frame BudgetBytes a.cpu.external c.cpu.external) : Charge a c := by
  obtain ⟨hf,hb⟩ := budget_eq (c := a) (d := c) fr
  change frameCount c = frameCount a at hf
  change byteCount c = byteCount a at hb
  exact ⟨Nat.le_of_eq hf.symm,Nat.le_of_eq hb.symm,fun h => Nat.le_trans (Nat.le_of_eq hf) h,fun h => Nat.le_trans (Nat.le_of_eq hb) h⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Charge.first (h : Tested x y) (ok : denied x = false)
    (pre : Matches (incFrame y) (view a)) (post : Matches (putFrame (incFrame y)) (view c)) :
    Charge a c := by
  have ff := frame_count pre
  have fa := frame_count post
  have ba := byte_count post
  have bf := byte_count pre
  change frameCount a = (EgressRun.frames y.ram).toNat at ff
  rw [h.ram] at ff
  change frameCount c =
    (memLoad (memStore y.ram 0x62a988 (incFrame y).regs[2]) 0x62a988 64).toNat at fa
  rw [word64_at,(store_values h).1] at fa
  change byteCount c =
    (memLoad (memStore y.ram 0x62a988 (incFrame y).regs[2]) 0x62a990 64).toNat at ba
  rw [read_past _ _ _ _ _ (by decide)] at ba
  have same : byteCount c = byteCount a := ba.trans bf.symm
  obtain ⟨inc,_,cap,_⟩ := accepted ok
  refine ⟨?_,Nat.le_of_eq same.symm,fun _ => Nat.le_trans (Nat.le_of_eq fa) cap,fun lim => Nat.le_trans (Nat.le_of_eq same) lim⟩
  rw [ff,fa,inc]
  exact Nat.le_succ _

omit [Kernel.Proofs.NetworkConfig] in
theorem Charge.second (h : Tested x y) (ok : denied x = false)
    (pre : Matches (addBytes (putFrame (incFrame y))) (view a))
    (post : Matches (putBytes (addBytes (putFrame (incFrame y)))) (view c)) :
    Charge a c := by
  have fa := frame_count post
  have ff := frame_count pre
  have ba := byte_count post
  have bf := byte_count pre
  let t := addBytes (putFrame (incFrame y))
  change frameCount c = (memLoad (memStore t.ram 0x62a990 t.regs[1]) 0x62a988 64).toNat at fa
  rw [read_past _ _ _ _ _ (by decide)] at fa
  have same : frameCount c = frameCount a := fa.trans ff.symm
  change byteCount a =
    (memLoad (memStore y.ram 0x62a988 (incFrame y).regs[2]) 0x62a990 64).toNat at bf
  rw [read_past _ _ _ _ _ (by decide),h.ram] at bf
  rw [(store_values h).2.2] at ba
  obtain ⟨_,inc,_,cap⟩ := charged_counts ok
  refine ⟨Nat.le_of_eq same.symm,?_,fun lim => Nat.le_trans (Nat.le_of_eq same) lim,fun _ => Nat.le_trans (Nat.le_of_eq ba) cap⟩
  rw [bf,ba,inc]
  exact Nat.le_add_right _ _

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => OtherStep Shield w e sig k a c o ∧ Charge a c

theorem ordinaryTick (s : Direct.NetRun.DenialVisit.Leaf Low w e sig k a c o) : Tick w e sig k a c o := by
  have log := s.1.1
  refine ⟨⟨⟨log.mono (fun _ hp => .inl hp.1),s.1.2⟩,s.2⟩,.same (log.frame.mono ?_)⟩
  exact fun _ hp => .inr (.inr (.inr (.inr (.inl hp))))

omit [Kernel.Proofs.NetworkConfig] in
theorem stackOnly {wr : Write} (safe : StackOnly.Allowed wr) :
    Avoids (Widen Low) wr.journal := by
  constructor
  · intro p v hit
    have hi := (safe.dest hit).1
    unfold Window
    omega
  · rintro p v hit (bound|words)
    · have hi := (safe.dest hit).1
      exact Nat.not_le_of_lt bound.2 (by omega)
    · have hi := (safe.dest hit).1
      have := words.bounds
      omega

omit [Kernel.Proofs.NetworkConfig] in
theorem leaf (cert : StackOnly.RxRoute.Cert n x Q) : LeafCert Low n x Q := by
  induction cert with
  | done ok => exact .done ok
  | step site ip g safe _ ih =>
    exact .issue ⟨⟨⟨site.site,site.other.mx⟩,site.other.close⟩,site.other.copy⟩ ip g
      (fun s => stackOnly (safe s)) ih

omit [Kernel.Proofs.NetworkConfig] in
theorem storeFrame (ip : y.pc = 0x207818) : OtherCert Shield 1 y (fun z => z = putFrame y) := by
  refine .issue (markOther _ _ ip207818 rfl (fun _ => rfl) rfl) ip ?_ ?_ ?_
  · change Inside Workspace (y.pc+7+(0x423169 : BitVec 32).signExtend 64) 8
    rw [ip]
    change Inside Workspace 0x62a988 8
    unfold Workspace
    direct_bounds
  · intro s
    change Avoids Shield (Write.store (y.pc+7+(0x423169 : BitVec 32).signExtend 64) y.regs[2]).journal
    rw [ip]
    change Avoids Shield (Write.store 0x62a988 y.regs[2]).journal
    refine .store (.store (by decide) (by decide)) ?_ (by decide)
    intro p hp bad
    apply bad.2
    unfold BudgetBytes Window
    change 0x62a988 ≤ p.toNat ∧ p.toNat < 0x62a990 at hp
    omega
  · intro s
    apply AvoidCert.done
    change (⟨y.pc+7,y.regs,y.flags,memStore y.ram
      (y.pc+7+(0x423169 : BitVec 32).signExtend 64) y.regs[2]⟩ : View) = putFrame y
    rw [ip] <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem storeBytes (ip : y.pc = 0x207822) : OtherCert Shield 1 y (fun z => z = putBytes y) := by
  refine .issue (markOther _ _ ip207822 rfl (fun _ => rfl) rfl) ip ?_ ?_ ?_
  · change Inside Workspace (y.pc+7+(0x423167 : BitVec 32).signExtend 64) 8
    rw [ip]
    change Inside Workspace 0x62a990 8
    unfold Workspace
    direct_bounds
  · intro s
    change Avoids Shield (Write.store (y.pc+7+(0x423167 : BitVec 32).signExtend 64) y.regs[1]).journal
    rw [ip]
    change Avoids Shield (Write.store 0x62a990 y.regs[1]).journal
    refine .store (.store (by decide) (by decide)) ?_ (by decide)
    intro p hp bad
    apply bad.2
    unfold BudgetBytes Window
    change 0x62a990 ≤ p.toNat ∧ p.toNat < 0x62a998 at hp
    omega
  · intro s
    apply AvoidCert.done
    change (⟨y.pc+7,y.regs,y.flags,memStore y.ram
      (y.pc+7+(0x423167 : BitVec 32).signExtend 64) y.regs[1]⟩ : View) = putBytes y
    rw [ip] <;> rfl

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
