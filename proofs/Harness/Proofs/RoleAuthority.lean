import Harness.Proofs.FdConfinement

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}

def canNet (m : Ram) (s : Fin 16) := memLoad m (Roles.procAddr s + 704) 32
def canFs (m : Ram) (s : Fin 16) := memLoad m (Roles.procAddr s + 708) 32
def canFork (m : Ram) (s : Fin 16) := memLoad m (Roles.procAddr s + 712) 32

def NetAuthorityConfined (m : Ram) : Prop := ∀ s : Fin 16, s ≠ 0 → canNet m s = 0
def FsForkAuthorityConfined (m : Ram) : Prop :=
  canFs m 0 = 0 ∧ canFork m 0 = 0 ∧ canFs m 2 = 0 ∧ canFork m 2 = 0

def AuthorityConfined (m : Ram) : Prop := NetAuthorityConfined m ∧ FsForkAuthorityConfined m
def GlobalConfinement (m : Ram) : Prop := ConfinedFds m ∧ AuthorityConfined m

def SameAuthority (m m' : Ram) : Prop :=
  ∀ s, canNet m' s = canNet m s ∧ canFs m' s = canFs m s ∧ canFork m' s = canFork m s

def SameFds (m m' : Ram) : Prop :=
  ∀ s j, fdOfile m' s j = fdOfile m s j ∧ fdFlags m' s j = fdFlags m s j

def NoBootPipes (m : Ram) (s : Fin 16) : Prop :=
  ∀ j d wr, fdOfile m s j ≠ (Pipes.object d wr).val + 1

theorem SameAuthority.trans {m'' : Ram} (h : SameAuthority m m') (g : SameAuthority m' m'') :
    SameAuthority m m'' := fun s =>
  ⟨(g s).1.trans (h s).1, (g s).2.1.trans (h s).2.1, (g s).2.2.trans (h s).2.2⟩

theorem SameAuthority.preserve (h : SameAuthority m m') (a : AuthorityConfined m) :
    AuthorityConfined m' :=
  ⟨fun s ne => (h s).1.trans (a.1 s ne), (h 0).2.1.trans a.2.1, (h 0).2.2.trans a.2.2.1,
   (h 2).2.1.trans a.2.2.2.1, (h 2).2.2.trans a.2.2.2.2⟩

theorem SameFds.preserve (h : SameFds m m') (c : ConfinedFds m) : ConfinedFds m' := by
  intro s j d wr e
  rw [(h s j).1] at e
  rw [(h s j).2]
  exact c s j d wr e

theorem SameFds.noBoot (h : SameFds m m') (c : NoBootPipes m slot) : NoBootPipes m' slot := by
  intro j d wr
  rw [(h slot j).1]
  exact c j d wr

theorem SameFds.valid (h : SameFds m m') (c : FdValidTable m slot) : FdValidTable m' slot := by
  intro j
  rw [(h slot j).1]
  exact c j

private theorem readZero (a : Word) (z : ramReadU32 m a = 0) : memLoad m a 32 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [← Pipes.bits, z]
  rfl

theorem globalConfinement_of_open (h : JobChannel.HTTPS.Agent.Open m) : GlobalConfinement m := by
  refine ⟨confinedFds_of_open h, ?_, ?_⟩
  · intro s ne
    have z := h.net s
    rw [ite_eq_right (show s.val ≠ 0 from fun e => ne (Fin.ext e))] at z
    exact readZero _ z
  · have a := h.workspace 0 (by decide)
    have b := h.workspace 2 (by decide)
    exact ⟨readZero _ a.1, readZero _ a.2, readZero _ b.1, readZero _ b.2⟩

theorem globalConfinement_atFirst {run : Harness.Spec.Runtime.Run large} {out : NicResult}
    (h : First cuts run k out) : GlobalConfinement (run.state k).cpu.external :=
  globalConfinement_of_open (JobChannel.HTTPS.Agent.atFirst h)

def ProcRange (s : Fin 16) (a b : Nat) (x : Word) : Prop :=
  0x20d210 + s.val * 912 + a ≤ x.toNat ∧ x.toNat < 0x20d210 + s.val * 912 + b

theorem procOffset (s : Fin 16) (n : Nat) (hn : n ≤ 912) :
    (Roles.procAddr s + BitVec.ofNat 64 n).toNat = 0x20d210 + s.val * 912 + n := by
  have := procAddr_val s
  rw [small_add (by omega), procAddr_val]

theorem sameAuthority_of_flow (fl : Flow r k l P)
    (off : ∀ s x, ProcRange s 704 716 x → ¬ P x) :
    SameAuthority (r.state k).cpu.external (r.state l).cpu.external := by
  intro s
  have field : ∀ n, 704 ≤ n → n ≤ 712 →
      memLoad (r.state l).cpu.external (Roles.procAddr s + BitVec.ofNat 64 n) 32 =
      memLoad (r.state k).cpu.external (Roles.procAddr s + BitVec.ofNat 64 n) 32 := by
    intro n lo hi
    have hn := procOffset s n (by omega)
    apply flowMemLoadEq fl _ _ (by omega)
    intro j hj
    have := small_add (a := Roles.procAddr s + BitVec.ofNat 64 n) (i := j) (by omega)
    exact off s _ ⟨by omega, by omega⟩
  exact ⟨field 704 (by decide) (by decide), field 708 (by decide) (by decide),
    field 712 (by decide) (by decide)⟩

theorem sameFds_of_flow (fl : Flow r k l P)
    (off : ∀ s x, ProcRange s 776 904 x → ¬ P x) :
    SameFds (r.state k).cpu.external (r.state l).cpu.external := by
  intro s j
  apply fdReadPreserved_of_flow fl
  intro b hb
  have := fdAddr_val s j
  have := small_add (a := fdAddr s j) (i := b) (by omega)
  exact off s _ ⟨by omega, by omega⟩

theorem sameAuthority_lifecycle (fl : Flow r k l (FdLifecycleMask sp slot)) :
    SameAuthority (r.state k).cpu.external (r.state l).cpu.external := by
  apply sameAuthority_of_flow fl
  intro s x hx
  unfold ProcRange at hx
  rintro (hs | hf | ho | hp | hr)
  · have := hs.1; omega
  · have := procFdBytes_bounds slot hf; omega
  · unfold AllOfileBytes at ho; omega
  · unfold AllPipeBytes at hp; omega
  · unfold RamfsBytes at hr; omega

theorem globalConfinement_stack (fl : Flow r k l (StackPart sp))
    (h : GlobalConfinement (r.state k).cpu.external) : GlobalConfinement (r.state l).cpu.external :=
  ⟨(sameFds_of_flow fl (by intro s x hx hs; unfold ProcRange at hx; have := hs.1; omega)).preserve h.1,
   (sameAuthority_of_flow fl (by intro s x hx hs; unfold ProcRange at hx; have := hs.1; omega)).preserve h.2⟩

theorem globalConfinement_readonly (fl : Flow r k l (fun _ => False))
    (h : GlobalConfinement (r.state k).cpu.external) : GlobalConfinement (r.state l).cpu.external :=
  globalConfinement_stack (sp := 0) (fl.allow fun _ => False.elim) h

end Channel
end JobChannel.HTTPS.Agent.Low
