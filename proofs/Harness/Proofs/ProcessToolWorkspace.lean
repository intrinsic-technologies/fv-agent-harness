import Harness.Proofs.ProcessToolFamily
import Harness.Proofs.ProcessToolHandles
import Harness.Proofs.ProcessToolAttribution

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent JobChannel.Harness
open Workspace (Op Request Attempt Scenario)

variable {r : KernelRun} {k n j : Nat} {p : Fin 16} {s : Scenario}

def OpenRecord (r : KernelRun) (k j : Nat) (p : Fin 16) (op : Op) : Prop :=
  match op with
  | .read fd _ => p = 1 ∧
    ∃ i f a h, Accepted r k h i f a ∧ a.tool = .readFile ∧
      Pipes.taken r k (j-k) .command = Pipes.taken r k (h-k) .command ∧
      OpenUse r k j fd (Workspace.work a.first) h
  | .write fd .. | .close fd | .listDir fd =>
    p = 1 ∧ ∃ path h, OpenUse r k j fd path h
  | _ => True

def Issues (r : KernelRun) (k n : Nat) (s : Scenario) : Prop :=
  ∀ (idx : Nat) j p, (fileCalls r k n)[idx]? = some (j,p) →
    ∃ q a, ((Workspace.program s (frames r k n)).filter ModelCall)[idx]? = some q ∧
      q.attempt = some a ∧ Issued r k j p q ∧ OpenRecord r k j p a.op ∧
      Reported r j (k+n) a

def PipeOnlyRoles (r : KernelRun) (k stop : Nat) : Prop :=
  ∀ j p, k ≤ j → j ≤ stop → User r.state j p → p.val < 3 → p ≠ 1 →
    ∀ fd o u, ¬ Files.File (r.state j) p fd o u

theorem descriptor_origin {op : Op}
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (bound : j ≤ k+n) (user : User r.state j p)
    (record : OpenRecord r k j p op) : DescriptorOrigin r k j p op := by
  cases op with
  | read fd want =>
    obtain ⟨rfl,i,f,a,h,_,_,_,used⟩ := record
    obtain ⟨u,opened⟩ := (recover_open files outside kept bound user used).2
    exact ⟨u,_,h,opened⟩
  | write | close | listDir =>
    obtain ⟨rfl,path,h,used⟩ := record
    obtain ⟨u,opened⟩ := (recover_open files outside kept bound user used).2
    exact ⟨u,path,h,opened⟩
  | _ => trivial

private theorem issued_args {q : Request} {a : Attempt} (request : q.attempt = some a)
    (issued : Issued r k j p q) : Arguments (r.state j) p a.op := by
  cases q with
  | setup | direct =>
    obtain rfl := Option.some.inj request
    exact issued.2.2
  | _ => exact False.elim issued

private theorem read_shape {x : PlatformState} {op : Op} (args : Arguments x p op)
    (number : x.cpu.GPR[0] = 0) : ∃ want, op = .read x.cpu.GPR[7].toNat want := by
  cases op with
  | read fd want => exact ⟨want, by rw [args.2.1]⟩
  | _ =>
    have nrEq := args.1
    simp [number, KernelRamfs.nr] at nrEq

theorem parent_read {o : Files.Description} {u : Files.Inode}
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (issues : Issues r k n s)
    (lo : k ≤ j) (hi : j < k+n) (entry : Transport.entered Spec.Runtime.large r.state j 1)
    (call : (r.state j).cpu.GPR[0] = 0)
    (file : Files.File (r.state j) 1 (r.state j).cpu.GPR[7].toNat o u) :
    ReadCommand r k j 1 u := by
  have member : (j,1) ∈ fileCalls r k n :=
    mem_fileCalls.mpr ⟨lo,hi,entry,.inl rfl,scalar_read_number call file⟩
  obtain ⟨idx,lt,atIndex⟩ := List.mem_iff_getElem.mp member
  obtain ⟨q,a,_,request,issued,record,_⟩ :=
    issues idx j 1 (by rw [List.getElem?_eq_getElem lt, atIndex])
  obtain ⟨want,read⟩ := read_shape (issued_args request issued) call
  rw [read] at record
  obtain ⟨_,i,f,act,h,accepted,tool,same,used⟩ := record
  have opened := recover_open files outside kept (Nat.le_of_lt hi) ⟨entry.1,entry.2.1⟩ used
  exact direct_read accepted tool same opened.2 file

theorem workspace
    (first : (r.state k).cpu.CPL = 3)
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (bytes : ByteHistory r k (k+n))
    (roles : PipeOnlyRoles r k (k+n)) (births : Births r k (k+n))
    (execs : ExecIssues r k (k+n))
    (net : ∀ j p, k ≤ j → j < k+n → Transport.entered Spec.Runtime.large r.state j p →
      ToolsImage r k j p → NoNetwork (r.state j) p)
    (initial : s.files = Harness.Spec.ToolsEffects.manifest.map Harness.Spec.ToolsEffects.Entry.file)
    (issues : Issues r k n s) : WorkspaceCalls r k n := by
  refine workspace_calls files (read_origins first files bytes ?_) net s initial ?_
  · intro j p o u lo hi entry call file
    by_cases parent : p = 1
    · subst p
      exact parent_read files outside kept issues lo hi entry call file
    have child : 3 ≤ p.val := Nat.le_of_not_lt fun boot =>
      roles j p lo (Nat.le_of_lt hi) ⟨entry.1,entry.2.1⟩ boot parent _ o u file
    refine child_read births execs ?_ child lo hi entry call file
    intro idx h q hit
    obtain ⟨request,_,_,_,issued,_⟩ := issues idx h q hit
    exact ⟨request,issued⟩
  · intro idx j p hit
    obtain ⟨q,a,model,request,issued,record,reported⟩ := issues idx j p hit
    obtain ⟨_,hi,entry,_⟩ := mem_fileCalls.mp (List.mem_of_getElem? hit)
    exact ⟨q,a,model,request,issued,
      descriptor_origin files outside kept (Nat.le_of_lt hi) ⟨entry.1,entry.2.1⟩ record,reported⟩

end Harness.Proofs.ProcessToolFiles
