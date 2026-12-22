import Kernel.Proofs.ProcessFileRegularLiveWalkStep

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessPath (AtIndex)
open Kernel.Proofs.Direct.ProcessFiles.Regular.Holders (LivePost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {x y : View} {s ret : Addr} {i : Fin 16} {j : Nat}

theorem liveLoop (E : Env x y s ret i j) : ∀ fuel k cur, j + 1 ≤ k + fuel → k ≤ j →
    cur.toNat < 256 → AtIndex x y i j cur k → CurrentLive x i cur →
      ∃ N, ∀ z, WalkAt x y s ret cur k z → Cert N z (fun w => Result x y s ret i j w ∧ LivePost x w i) := by
  intro fuel
  induction fuel with
  | zero => intro k cur h hk; omega
  | succ fuel ih =>
    intro k cur hf hk hv loc live
    rcases liveStep E hk hv loc with ⟨c,hc⟩ | ⟨c,k',cur',lt,kj,hv',loc',keep,hc⟩
    · exact ⟨c,hc live⟩
    · obtain ⟨N,hN⟩ := ih k' cur' (by omega) kj hv' loc' (live.next keep)
      exact ⟨c + N,fun z hz => (hc z hz).bind fun z' hz' => hN z' hz'⟩

theorem walkLive (c : Copied x s ret y) (st : Stack s) (buf : Buffer x.regs[2])
    (name : NameBuf x.regs[9]) (sep : Separate x.regs[2] 256 x.regs[9] 61) (out : Outputs x s)
    (low : ret.toNat < 2^30) (caller : x.regs[7] = proc lm i) (cwdOk : (Resolve.cwd x.ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent x.ram p).toNat < 256) :
    ∃ n, Cert n y (fun z => Complete x y s ret i z ∧ LivePost x z i) := by
  rcases c.outcome with bad | ⟨j,ax,nul⟩
  · exact ⟨10,(PathFailure.Copied.error_post c st low bad).weaken fun _ no =>
      ⟨⟨no.1,fun eq => (no.2 eq).elim⟩,liveError no.2⟩⟩
  by_cases j0 : j = 0
  · subst j0
    exact ⟨14,(PathFailure.Copied.empty_post c st low buf ax nul).weaken fun _ no =>
      ⟨⟨no.1,fun eq => (no.2 eq).elim⟩,liveError no.2⟩⟩
  have E : Env x y s ret i j := ⟨c,st,buf,name,sep,out,low,caller,nul,parents⟩
  have prep := c.prepare st buf name caller ax nul j0
  obtain ⟨N,hN⟩ := liveLoop E (j+1) 0 _ (by omega) (Nat.zero_le _)
    (startAt.bound cwdOk (memLoad y.ram x.regs[2] 8)) ProcessPath.initial CurrentLive.initial
  refine ⟨_,prep.bind (m := N) fun z rd => ?_⟩
  have scratch : Frame (scratchSafe x s) x.ram z.ram :=
    (c.frame.mono fun _ hp => hp.1).trans ((rd.frame st name).mono fun _ hp => ⟨hp.1.1,hp.2⟩)
  refine (hN z ⟨rd.pc,rd.toCursor,rd.locals c st name,rd.path st name buf sep,scratch⟩).weaken ?_
  exact fun _ ⟨h,live⟩ => ⟨⟨h.1,fun ok => ⟨(h.2 ok).1,j,ax,nul.small,(h.2 ok).2⟩⟩,live⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
