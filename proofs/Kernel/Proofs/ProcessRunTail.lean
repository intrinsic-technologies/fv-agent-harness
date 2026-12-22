import Kernel.Proofs.ProcessRunCwd
import Kernel.Proofs.KernelObjects.Ramfs.Addresses

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Direct.FsRecovery (Bounded descriptor_nat)
open Direct.FsRecovery.Fork (loopCost stack_entry output output_proc output_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p c : Fin 16} {m n : Ram} {rs : Regs} {x y : View} {pid : BitVec 32}

def fdBytes (p : Fin 16) := Window (0x20d210 + 912*p.val + 776) 128

theorem same_entry (h : Frame (fdBytes p) m n) (d : Fin 32) : Direct.FsRecovery.entry n p d = Direct.FsRecovery.entry m p d := by
  apply h.load
  unfold Inside fdBytes Window
  rw [descriptor_nat]
  exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

theorem cost_eq (p : Fin 16) (a b : Ram) (eq : ∀ d, Direct.FsRecovery.entry a p d = Direct.FsRecovery.entry b p d)
    (j : Nat) : loopCost a p j = loopCost b p j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [loopCost,ih,eq]

def fdCost (m : Ram) (p : Fin 16) := 3 + (1 + (loopCost m p 32 + 2))

theorem fd_cost (h : Frame (fdBytes p) m n) (bp : Addr) :
    Direct.FsRecovery.Fork.cost n bp p = fdCost m p := by
  have eq := cost_eq p (Direct.FsRecovery.Fork.stack n bp) m
    (fun d => (stack_entry n bp p d).trans (same_entry h d)) 32
  unfold Direct.FsRecovery.Fork.cost fdCost
  rw [eq]

theorem fd_cost_frame (h : Frame (fdBytes p) m n) : fdCost n p = fdCost m p := by
  unfold fdCost
  rw [cost_eq p n m (same_entry h)]

theorem context_fds (m : Ram) (p c i : Fin 16) :
    Frame (fdBytes i) m (contextRam m p c) := by
  refine (context_frame m p c).mono ?_
  intro q hq
  unfold fdBytes Window at hq
  unfold outsideContext Window
  by_cases same : i.val = c.val <;> constructor <;> omega

theorem cwd_fds (c i : Fin 16) (small : (cwd m p).toNat < 256) :
    Frame (fdBytes i) m (cwdRam m p c) := by
  refine (cwd_frame c small).mono ?_
  intro q hq
  unfold fdBytes Window at hq
  unfold outsideCwd Window
  by_cases same : i.val = c.val <;> refine ⟨?_,?_,?_⟩ <;> omega

theorem cwd_other (c i : Fin 16) (ne : i ≠ c) (small : (cwd m p).toNat < 256) :
    cwd (cwdRam m p c) i = cwd m i := by
  apply (cwd_frame c small).load
  have diff : i.val ≠ c.val := fun eq => ne (Fin.ext eq)
  unfold Inside outsideCwd Window
  rw [field_nat i (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by refine ⟨?_,?_,?_⟩ <;> omega⟩

theorem context_cwd (m : Ram) (p c i : Fin 16) : cwd (contextRam m p c) i = cwd m i := by
  apply (context_frame m p c).load
  unfold Inside outsideContext Window
  rw [field_nat i (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩

def filesRam (m : Ram) (p c : Fin 16) := cwdRam (contextRam m p c) p c
def tailRam (m : Ram) (bp : Addr) (p c : Fin 16) :=
  publishRam (output (filesRam m p c) bp p c) c

theorem files_fds (c i : Fin 16) (small : (cwd m p).toNat < 256) :
    Frame (fdBytes i) m (filesRam m p c) :=
  (context_fds m p c i).trans (cwd_fds c i (by rw [context_cwd]; exact small))

theorem files_bound (c : Fin 16) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) : Bounded (filesRam m p c) p :=
  descriptors_stable (files_fds c p small) bound

theorem published_frame (m : Ram) (c : Fin 16) :
    Frame (fun q => ¬ Window (0x20d210 + 912*c.val + 688) 4 q) m (publishRam m c) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · rw [field_nat c (by decide)]
    omega
  · intro q h lo hi
    rw [field_nat c (by decide)] at lo hi
    exact h ⟨lo,hi⟩

def afterPublish (c i : Fin 16) (q : Addr) :=
  Window (0x20d210 + 912*i.val) 776 q ∧ ¬ Window (0x20d210 + 912*c.val + 688) 4 q

theorem tail_fields (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (i : Fin 16) :
    Frame (afterPublish c i) (filesRam m p c) (tailRam m bp p c) :=
  ((output_proc diff (files_bound c small bound) bp).mono
    (fun _ h => ⟨i,h.1⟩)).trans ((published_frame _ c).mono fun _ h => h.2)

theorem tail_cwd (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (i : Fin 16) :
    cwd (tailRam m bp p c) i = if i = c then cwd m p else cwd m i := by
  have same : cwd (tailRam m bp p c) i = cwd (filesRam m p c) i := by
    apply (tail_fields diff small bound bp i).load
    unfold Inside afterPublish Window
    rw [field_nat i (by decide)]
    refine ⟨by omega,by omega,?_⟩
    intro q lo hi
    by_cases eq : i.val = c.val <;> refine ⟨⟨?_,?_⟩,?_⟩ <;> omega
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  rw [same,filesRam]
  split
  · subst i
    exact (cwd_words c hi).1.trans (context_cwd _ _ _ _)
  · rename_i ne
    exact (cwd_other c i ne hi).trans (context_cwd _ _ _ _)

def tailCost (m : Ram) (p : Fin 16) := 8 + (7 + (fdCost m p + 8))

theorem fork_tail (pc : x.pc = 0x201550) (sp : x.regs[4] = 0x123fef0)
    (a : ForkLocals rs p c x.regs) (root : x.regs[0] = c6iMetalLayout.slotPml4 c)
    (small : (cwd x.ram p).toNat < 256) (diff : p ≠ c) (bound : Bounded x.ram p)
    (prepared : Prepared x.ram c pid) (saved : ForkSaved rs x.ram) :
    Cert (tailCost x.ram p) x (fun z => ∃ bp, ForkReturn rs (tailRam x.ram bp p c) (pid.setWidth 64) z) := by
  unfold tailCost
  apply Cert.bind (fork_install pc sp a root)
  intro y h
  have ds : Frame (fdBytes p) x.ram y.ram := h.ram.symm ▸ context_fds x.ram p c p
  have hi : (cwd y.ram p).toNat < 256 := by rw [h.ram,context_cwd]; exact small
  have cert := fork_directory h.pc h.sp h.regs hi diff (descriptors_stable ds bound)
    (prepared.frame h.roles) (saved.frame h.stack)
  dsimp only at cert
  rw [fd_cost (ds.trans (cwd_fds c p hi)),h.ram] at cert
  exact cert.weaken fun _ post => ⟨y.regs[5],post⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
