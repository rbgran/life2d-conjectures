import AgarDensity.Tables4x4x2

namespace AgarDensity

def bs44_3 : ByteArray := buildReachChunk 3

theorem reach_chunk_3 : checkReachChunk 3 bs44_3 = true := by
  native_decide

theorem score_chunk_3 : checkScoreChunk 3 bs44_3 = true := by
  native_decide

end AgarDensity
