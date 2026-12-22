import Kernel.Proofs.FlowCertTransportEarlySample
import Kernel.Proofs.NicExecDirectionPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open LoaderBoundary.Direction (Marked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def SafeSite (x : View) (pc : Addr) (op : Form) : Prop :=
  (Site (Marked Direct.Site) pc op ∧ ∀ s, Journal (op.eval x s).write.journal) ∨
    Site (Marked FlowCert.DmaSite) pc op

inductive GuardPath : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → GuardPath 0 x Q
  | issue {n x Q pc op} : SafeSite x pc op → x.pc = pc → op.guard x →
      (∀ sample, GuardPath n ((op.eval x sample).apply x) Q) → GuardPath (n+1) x Q

variable {x : View} {n m : Nat} {Q R : View → Prop} {pc : Addr} {op : Form}
variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem SafeSite.original (site : SafeSite x pc op) : FlowCert.SafeSite x pc op := by
  rcases site with ⟨s,log⟩ | s
  · exact .inl ⟨s.original.1,fun sample => (log sample).1⟩
  · exact .inr s.original.1

omit [Kernel.Proofs.NetworkConfig] in
theorem SafeSite.outside (site : SafeSite x pc op) : OutsideEntry pc :=
  site.elim (fun s => ⟨s.1.skip,s.1.rx⟩) (fun s => ⟨s.skip,s.rx⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem SafeSite.flags (site : SafeSite x pc op) (sample : Sample) :
    dfBit (op.eval x sample).flags = dfBit x.flags :=
  site.elim (fun s => s.1.original.2 x sample) (fun s => s.original.2 x sample)

omit [Kernel.Proofs.NetworkConfig] in
theorem dmaAvoid {z : Write} (h : FlowCert.DmaWrite z) :
    ∀ p v, (p,v) ∈ z.journal → ¬ BudgetBytes p := by
  intro p v hit
  cases z with
  | none => contradiction
  | @store k a val =>
    change Inside FlowCert.Dma a (k/8) at h
    obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p val v).mp hit
    have := (h.byte j hj).bounds
    unfold BudgetBytes Window
    omega

theorem SafeSite.avoid (site : SafeSite x pc op) (ip : x.pc = pc) (guard : op.guard x)
    (h : Live.Ready w e b) (back : FlowCert.DmaBacked b.cpu.external)
    (clear : ¬ Resume.Pending b) (hx : Matches x (view b)) (sample : Sample) :
    ∀ p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ BudgetBytes p := by
  rcases site with ⟨_,log⟩ | dma
  · exact (log sample).2
  · have here : b.cpu.RIP = pc := hx.pc.trans ip
    obtain ⟨g,eq⟩ := dma.original.1.stable hx guard
    obtain ⟨_,_,allow,_⟩ := FlowCert.DmaSite.issue (here.symm ▸ dma.original.1) h clear back g sample
    rw [eq] at allow
    exact dmaAvoid allow

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.guarded (h : GuardPath n x Q) : FlowCert.GuardPath n x Q := by
  induction h with
  | done hx => exact .done hx
  | issue site ip g _ ih => exact .issue site.original ip g ih

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.ofGuard (h : DirGuard n x Q) : GuardPath n x Q := by
  induction h with
  | done hx => exact .done hx
  | issue site ip g safe _ ih => exact .issue (.inl ⟨site,safe⟩) ip g ih

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.bind (h : GuardPath n x Q) (next : ∀ y, Q y → GuardPath m y R) :
    GuardPath (n+m) x R := by
  induction h with
  | done hx => rw [Nat.zero_add]; exact next _ hx
  | issue site ip g _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g fun sample => ih sample next

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.weaken (h : GuardPath n x Q) (f : ∀ y, Q y → R y) : GuardPath n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.direction (h : GuardPath n x Q) :
    GuardPath n x (LoaderBoundary.KeepsDirection x Q) := by
  induction h with
  | done result => exact .done ⟨result,rfl⟩
  | issue site ip guard _ ih =>
    refine .issue site ip guard fun s => (ih s).weaken ?_
    intro y endState
    exact ⟨endState.1,endState.2.trans (site.flags s)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.atPc (eq : x.pc = pc)
    (path : GuardPath n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : GuardPath n x Q := by
  rw [← eq] at path
  exact path

omit [Kernel.Proofs.NetworkConfig] in
theorem GuardPath.noStore (site : Site (Marked Direct.Site) pc op) (ip : x.pc = pc)
    (g : op.guard x) (clean : ∀ s, (op.eval x s).write = .none)
    (cont : ∀ s, GuardPath n ((op.eval x s).apply x) Q) : GuardPath (n+1) x Q := by
  refine .issue (.inl ⟨site,?_⟩) ip g cont
  intro s
  rw [clean]
  exact Journal.nil

end Kernel.Proofs.Direct.NetRun.Early
